module

import Mathlib.Data.BitVec

public import Minecraft.Computability.Statements
public import Minecraft.Decoration.Definition
public import Minecraft.Reference

import Mathlib.Tactic.Ring.RingNF
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- same as `x | 1LL`: force the low bit on, so the multiplier is odd
theorem odd_or_one (x : u64) : Odd (x ||| 1).toNat := by
  simp [Nat.odd_iff, BitVec.toNat_or]

-- drop the decorationSeed wrapper; only the odd pair `a, b` matters
theorem remove_rng (world chunkX chunkZ : u64) :
    ∃ a b : u64, Odd a.toNat ∧ Odd b.toNat ∧
      decorationSeed world chunkX chunkZ = (16 * chunkX * a + 16 * chunkZ * b) ^^^ world := by
  let s0 := xSetSeed world
  let x1 := (nextLongJ s0).1
  let s1 := (nextLongJ s0).2
  let x2 := (nextLongJ s1).1
  exact ⟨x1 ||| 1, x2 ||| 1, odd_or_one x1, odd_or_one x2, rfl⟩

-- Lean will not see through `ctz` on its own, so say it outright:
-- every `u64` with at least `k` trailing zeros is divisible by `2 ^ k`
theorem u64_divisible_by_pow2_of_ctz {x : u64} {k : Nat}
    (hk : k ≤ x.ctz.toNat) : 2 ^ k ∣ x.toNat := by
  rw [Nat.dvd_iff_mod_eq_zero, ← BitVec.toNat_setWidth]
  suffices x.setWidth k = 0 by simp [this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  exact BitVec.getLsbD_false_of_lt_ctz (by omega)


theorem odd_u64_decomp {a : u64} (ha : Odd a.toNat) :
    ∃ r : u64, a = 2 * r + 1 := by
  rcases ha with ⟨r, hr⟩
  use BitVec.ofNat 64 r
  rw [(BitVec.toNat_eq_nat.mp hr).2, BitVec.ofNat_add, BitVec.ofNat_mul]
  rfl

-- `32 * x` vanishes on the low `k + 5` bits whenever `2 ^ k ∣ x.toNat` and `k ≤ 59`
theorem setWidth_32_mul_shiftLeft_eq_zero (x : u64) (k : Nat) :
    (32 * (x <<< k)).setWidth (k + 5) = 0 := by
  have hmul : (32 : u64) * (x <<< k) = (x <<< k) <<< 5 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, mul_comm]
  rw [hmul, ← BitVec.shiftLeft_add]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem shiftLeft_ushiftRight_of_dvd {x : u64} {k : Nat}
    (hdiv : 2 ^ k ∣ x.toNat) : (x >>> k) <<< k = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel hdiv, Nat.mod_eq_of_lt x.isLt]


/--
This is the 2-adic step: strip the odd factor.
Roughly speaking this is the only algebra where `+`, `-`, `*` and the
bitwise ops `^^^`, `&&&`, `|||` act as one kind of operation (T-functions),
shifting the information up.

The invariant we care about is the *1-Lipschitz (congruence-preservation)*
property. Anything `decorationSeed` does keeps a shared factor of `2^k`.
Sound familiar... if `chunkX` and `chunkZ` share `2^k`, the search drops by `2^k`.

Why strip the odd factor? A 2-adic number splits in two: the `2^k`, and
everything before it.

00001001010101010010101011000000000
0000100101010101001010101|000000000
100101010101001010101 with 1 in the middle, and 9 zeros
2-adic: 100101010101001010101 with 9 zeros

Notice how we omitted the 1. The 1 is a barrier, so the number is an odd
multiplier times an exponent.
-/
theorem strip_odd (x a : u64) {k : Nat}
    (hk : k ≤ 59) (ha : Odd a.toNat) :
    (16 * (x <<< k) * a).setWidth (k + 5) = (16 * (x <<< k)).setWidth (k + 5) := by
  obtain ⟨r, rfl⟩ := odd_u64_decomp ha
  have hle : k + 5 ≤ 64 := by omega
  have hsplit : 16 * (x <<< k) * (2 * r + 1) = 32 * (x <<< k) * r + 16 * (x <<< k) := by ring
  rw [hsplit, BitVec.setWidth_add _ _ hle, BitVec.setWidth_mul _ _ hle,
    setWidth_32_mul_shiftLeft_eq_zero]
  simp


theorem two_adic_truncate (chunkX chunkZ a b : u64) {k : Nat}
    (hk : k ≤ 59) (ha : Odd a.toNat) (hb : Odd b.toNat) :
    (16 * (chunkX <<< k) * a + 16 * (chunkZ <<< k) * b).setWidth (k + 5) =
      (16 * (chunkX <<< k) + 16 * (chunkZ <<< k)).setWidth (k + 5) := by
  have hle : k + 5 ≤ 64 := by omega
  rw [BitVec.setWidth_add (16 * (chunkX <<< k) * a) (16 * (chunkZ <<< k) * b) hle,
    BitVec.setWidth_add (16 * (chunkX <<< k)) (16 * (chunkZ <<< k)) hle,
    strip_odd chunkX a hk ha, strip_odd chunkZ b hk hb]

/--
Whenever chunkX and chunkZ are both divisible by 2^k, you can directly recover
k bits of world (bits 5 through k + 4) from the public decorationSeed (D) and
mask = 16 * chunkX + 16 * chunkZ.

The theory behind it is, once again, 2-adic analysis and T-functions.
-/
public theorem lipschitz_low_bits_eq (world chunkX chunkZ : u64) {k : Nat}
    (hk : k ≤ 59) (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat) :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (D ^^^ mask).setWidth (k + 5) = world.setWidth (k + 5) := by
  intro D mask
  obtain ⟨a, b, ha, hb, hD⟩ := remove_rng world chunkX chunkZ

  -- confirmation of our truncation by k + 5 works
  have htruncate :
      (16 * chunkX * a + 16 * chunkZ * b).setWidth (k + 5) = mask.setWidth (k + 5) := by
    have h := two_adic_truncate (chunkX >>> k) (chunkZ >>> k) a b hk ha hb
    rwa [shiftLeft_ushiftRight_of_dvd hx, shiftLeft_ushiftRight_of_dvd hz] at h

  -- Linearize `decorationSeed` on the low `k + 5` bits
  have hlinearize :
      D.setWidth (k + 5) = mask.setWidth (k + 5) ^^^ world.setWidth (k + 5) := by
    simp only [D, mask, hD, BitVec.setWidth_xor, htruncate]
  rw [BitVec.setWidth_xor, hlinearize,
    BitVec.xor_comm (mask.setWidth (k + 5)) (world.setWidth (k + 5)),
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem lipschitz_bit_recovery (world chunkX chunkZ : u64) {k : Nat}
    (hk : k ≤ 59) (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat) :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2 ^ k = ((D ^^^ mask) >>> 5).toNat % 2 ^ k := by
  -- Cancel `16 * chunkX + 16 * chunkZ` via XOR self-inverse on the low `k + 5` bits
  have hlow := lipschitz_low_bits_eq world chunkX chunkZ hk hx hz

  -- Drop the bottom 5 bits via `>>> 5` to recover `(world >>> 5).toNat % 2 ^ k`
  have hdiv := congrArg (fun v => v.toNat / 2 ^ 5) hlow
  simpa only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_left_div_self] using hdiv.symm


/-
# 2-adic theorem to reduce seed space (informally)
If I can represent chunk x-coordinate as 2^x and y-coordinate as 2^y,
there is min(x, y) bits of information that is leaked from the world seed
that we can directly access.

The expected information gained is (counting each bit revealed once each term):
x%2=0 + x%4=0 + x%8=0 + x%16=0 + ...
1/4   + 1/16  + 1/64  + 1/256  + ... = 1/3 bit

Reduction of roughly 20.63%, leaving 79.37% of 2^59 searchspace.

This property is best used strategically to reduce search space, i.e. go to a chunk
that has both coords a multiple of 16 or 32.
-/

-- **How many bits can we reduce?**
-- If chunkX and chunkZ share a factor of 2^k, then we can reduce
-- the search space by 2^k. As an example, if the two coordinates are even, then we
-- can reduce the search space by a factor of 2, bringing it down to 2^58.
-- However, if only one of them is even, it doesn't count.
public theorem exact_2adic_coord_partition
    (world chunkX chunkZ : u64) {k : Nat}
    (hk : k ≤ 59) (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat) :
    let D := decorationSeed world chunkX chunkZ
    let offset := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2 ^ k = ((D ^^^ offset) >>> 5).toNat % 2 ^ k :=
  lipschitz_bit_recovery world chunkX chunkZ hk
    (u64_divisible_by_pow2_of_ctz hx) (u64_divisible_by_pow2_of_ctz hz)




-- AI
public theorem decoration_seed_2pow59_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (59 : ℕ)) := by
  intro cx cz
  let sys : ArxGf2System :=
    { nRows   := 123
      nCols   := 123
      rows    := ((List.range 123).map fun r => 1#123 <<< r).toArray
      carries := []
      obs     := List.range 64
      targets := List.range 5 ++ (List.range 59).map (· + 64) }
  let circ : Circuit :=
    { guesses := (List.range 59).map (· + 64)
      steps   := [] }
  have hcheck : circ.check sys = true := by decide +kernel
  -- The checked circuit has no steps: rows `0..63` hold the observation, `64..122` the guess.
  have hsteps : circ.steps = [] := rfl
  have hstate : ∀ ob gb : ℕ → Bool, circ.evalState sys ob gb =
      loadBitsGo gb circ.guesses 0 (loadBitsGo ob sys.obs 0 (Array.replicate sys.nRows false)) := by
    intro ob gb
    simp only [Circuit.evalState, hsteps, List.foldl_nil]
  have hobsIdx : ∀ r (h : r < sys.obs.length), sys.obs[r] = r := by simp [sys]
  have hguessIdx : ∀ i (h : i < circ.guesses.length), circ.guesses[i] = 64 + i := by
    simp [circ, Nat.add_comm]
  have hguessLen : circ.guesses.length = 59 := by simp [circ]
  have htraceObs : ∀ (ob : BitVec sys.obs.length) (gb : BitVec circ.guesses.length) (r : ℕ),
      r < 64 → (circ.evalState sys ob.getLsbD gb.getLsbD).getD r false = ob.getLsbD r := by
    intro ob gb r hr
    have hload := getD_loadBitsGo ob.getLsbD sys.obs List.nodup_range 0
      (Array.replicate sys.nRows false) (fun r' hr' => by simp [sys] at hr' ⊢; omega) r
      (by simpa [sys] using hr)
    rw [hobsIdx, Nat.zero_add] at hload
    rw [hstate, getD_loadBitsGo_of_not_mem _ _ _ _ (by simp [circ]; omega), hload]
  have htraceGuess : ∀ (ob : BitVec sys.obs.length) (gb : BitVec circ.guesses.length) (i : ℕ),
      i < 59 → (circ.evalState sys ob.getLsbD gb.getLsbD).getD (64 + i) false = gb.getLsbD i := by
    intro ob gb i hi
    have hsize : (loadBitsGo ob.getLsbD sys.obs 0 (Array.replicate sys.nRows false)).size = 123 := by
      rw [size_loadBitsGo, Array.size_replicate]
    have hload := getD_loadBitsGo gb.getLsbD circ.guesses
      (List.nodup_range.map fun _ _ h => Nat.add_right_cancel h) 0
      (loadBitsGo ob.getLsbD sys.obs 0 (Array.replicate sys.nRows false))
      (by rw [hsize]; simp only [circ, List.mem_map, List.mem_range]; omega) i (hguessLen ▸ hi)
    rw [hguessIdx, Nat.zero_add] at hload
    rw [hstate, hload]
  let mask : u64 := 16 * cx + 16 * cz
  let E : u64 → u64 := fun d => d ^^^ mask
  let G : u64 → BitVec 59 := fun w => (w >>> 5).setWidth 59
  let basis : u64 → BitVec sys.nCols := fun w => G w ++ E (decorationSeed w cx cz)
  have hunit : ∀ (b : BitVec sys.nCols) (r : ℕ), r < 123 →
      sys.evalRow b r = b.getLsbD r := by
    intro b r hr
    have hrow : sys.evalRow b r = gf2InnerProduct (1#123 <<< r) b := by
      simp [ArxGf2System.evalRow, ArxGf2System.row, sys, Array.getD, hr]
    rw [hrow, gf2Dot_unit b r hr]
  have hbasis : ∀ (w : u64) (j : ℕ), (basis w).getLsbD j =
      if j < 64 then (E (decorationSeed w cx cz)).getLsbD j else (G w).getLsbD (j - 64) :=
    fun w j => BitVec.getLsbD_append
  have hobsLen : sys.obs.length = 64 := by simp [sys]
  have htgtLen : sys.targets.length = 64 := by simp [sys]
  let model : prngToBitReconstructor sys (decorationObs cx cz) :=
    { basisOf    := basis
      extractObs := fun d => (E d).cast hobsLen.symm
      packTarget := fun t => t.cast htgtLen
      carries_ok := fun _ _ hrel => by simp [sys] at hrel
      obs_ok     := fun x => by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [getLsbD_packTrace _ _ j hj, BitVec.getLsbD_cast]
        have hj' : j < 64 := by omega
        have hidx : sys.obs[j] = j := by
          dsimp only [sys]
          exact List.getElem_range (by simp; omega)
        refine Eq.symm (((congrArg (sys.evalRow (basis x)) hidx).trans
          ((hunit (basis x) j (by omega)).trans (hbasis x j))).trans ?_)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj')]
        rfl
      target_ok  := fun x => by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [BitVec.getLsbD_cast, getLsbD_packTrace _ _ j (by omega)]
        by_cases hj5 : j < 5
        · have hidx : sys.targets[j]'(by omega) = j := by
            simp [sys, hj5]
          refine ((congrArg (sys.evalRow (basis x)) hidx).trans
            ((hunit (basis x) j (by omega)).trans (hbasis x j))).trans ?_
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          have hlow := congrArg (fun v => v.getLsbD j)
            (lipschitz_low_bits_eq x cx cz (k := 0) (by omega) (Nat.one_dvd _) (Nat.one_dvd _))
          simpa [E, mask, BitVec.getLsbD_setWidth, hj5] using hlow
        · have hidx : sys.targets[j]'(by omega) = 64 + (j - 5) := by
            simp [sys, List.getElem_append, hj5]; omega
          refine ((congrArg (sys.evalRow (basis x)) hidx).trans
            ((hunit (basis x) (64 + (j - 5)) (by omega)).trans (hbasis x (64 + (j - 5))))).trans ?_
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          simp [G, BitVec.getLsbD_ushiftRight,
            show 64 + (j - 5) - 64 = j - 5 by omega, show j - 5 < 59 by omega,
            show 5 + (j - 5) = j by omega] }
  let U : VerifiedUnranker (decorationObs cx cz) (model.mkReconstructor circ hcheck).witness
      (2 ^ 59) :=
    { valid         := fun _ _ => True
      unrank        := fun _ g => BitVec.ofNat _ g.val
      witness_valid := fun _ => trivial
      unrank_surj   := fun _ x _ =>
        ⟨⟨x.toNat, by simpa [circ] using x.isLt⟩, by simp⟩ }
  -- The whole decoder as one circuit: the low 5 bits are the observation's, negated where the
  -- chunk mask has a 1, and the other 59 are the guess index in binary. At most 10 gates.
  have hw : digitWidth [2 ^ 59] = 59 := by
    show Nat.clog 2 (2 ^ 59) + digitWidth [] = 59
    rw [Nat.clog_pow 2 59 one_lt_two]
    rfl
  let flips : List (Fin 64) := (List.finRange 64).filter fun i => i.val < 5 && mask.getLsbD i
  let select : Fin 64 → Fin (64 + digitWidth [2 ^ 59]) := fun j =>
    if j.val < 5 then Fin.castAdd _ j else Fin.natAdd 64 ⟨j - 5, by rw [hw]; omega⟩
  have hselLo : ∀ (j : ℕ) (hj : j < 64), j < 5 → select ⟨j, hj⟩ = Fin.castAdd _ ⟨j, hj⟩ := by
    intro j hj h5
    simp [select, h5]
  have hselHi : ∀ (j : ℕ) (hj : j < 64) (h5 : ¬ j < 5),
      select ⟨j, hj⟩ = Fin.natAdd 64 ⟨j - 5, by rw [hw]; omega⟩ := by
    intro j hj h5
    simp [select, h5]
  have hdecoder : ConcreteUFast u64 65536 (2 ^ 59) 64 fun o g =>
      RawBits.toBits ((model.mkReconstructor circ hcheck).reconstruct o (U.unrank o g)) := by
    refine ⟨[2 ^ 59], by simp,
      ⟨(notList flips).comp (Cslib.Circuits.Circuit.wiring _ select)⟩, ?_, fun o g => ?_⟩
    · have hlen : flips.length ≤ 64 :=
        (List.length_filter_le _ _).trans (List.length_finRange (n := 64)).le
      simp only [AffineLUTSpec.gateCost, Cslib.Circuits.Circuit.cost_comp,
        Cslib.Circuits.Circuit.cost_wiring, cost_notList]
      omega
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, ↓reduceDIte,
        Cslib.Circuits.Circuit.eval_comp]
      rw [eval_notList _ ((List.nodup_finRange 64).filter _), Cslib.Circuits.Circuit.eval_wiring]
      change _ = ((circ.evalBool sys ((E o).cast hobsLen.symm)
        (BitVec.ofNat _ g.val)).cast htgtLen).getLsbD j
      rw [BitVec.getLsbD_cast, Circuit.evalBool, getLsbD_packTrace _ _ j (by simp [sys]; omega)]
      by_cases hj5 : j < 5
      · have hidx : sys.targets[j]'(by simp [sys]; omega) = j := by simp [sys, hj5]
        simp only [hidx, htraceObs _ _ j (by omega), BitVec.getLsbD_cast, Function.comp_apply,
          hselLo j hj hj5, inputWires, Fin.append_left]
        change _ = (o ^^^ mask).getLsbD j
        cases ho : o[j] <;> cases hm : mask[j] <;>
          simp [BitVec.getLsbD_eq_getElem hj, ho, hm, hj5, RawBits.toBits]
      · have hidx : sys.targets[j]'(by simp [sys]; omega) = 64 + (j - 5) := by
          simp [sys, List.getElem_append, hj5]; omega
        simp only [hidx, htraceGuess _ _ (j - 5) (by omega), Function.comp_apply,
          hselHi j hj hj5, inputWires_natAdd, digitBits_singleton, BitVec.getLsbD_ofNat]
        simp [hguessLen, hj5, show j - 5 < 59 by omega]
  let Fast : perGuessCostClass u64 u64 := fun N decode =>
    PrunedCircuitIRFast sys model (fun _ _ _ => True) N decode ∧
      ConcreteUFast u64 65536 N 64 fun o g => RawBits.toBits (decode o g)
  exact ⟨Fast, ⟨sys, model, rfl⟩, 2 ^ 59, by norm_num, by norm_num,
    haveToGuessXTimes_of_unrankedDecoder model circ hcheck rfl U
      ⟨⟨_, circ, hcheck, rfl, U.unrank, trivial, rfl⟩, hdecoder⟩⟩
