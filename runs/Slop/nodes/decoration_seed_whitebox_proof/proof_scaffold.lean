-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
/-!
Proof outline for `decoration_seed_whitebox_proof`.

`decorationSeed w chunkX chunkZ` is inverted with at most `2^58` guesses and
`65536` gates.

* If `chunkX` and `chunkZ` are both even, the low 6 bits of `w` are recoverable
  from the output, so `2^58` guesses suffice. That case is proved below.
* Otherwise the low 5 bits of `w` are still recoverable. Partition the remaining
  bits into 4-element cosets. If no coset contains three seeds with the same
  output, the decoder `cosetDecode` evaluates the forward circuit twice and
  returns a matching candidate. Such a partition exists when the total number
  of colliding triples is `< 2^114`.

The three lemmas in `-- [START_SUBGOALS]` are the remaining work: a cheap
forward circuit, the 2-evaluation decoder, and the triple-collision bound.
-/

/-- All `n`-bit words, as a `Finset`. Used because this import does not provide
`Fintype (BitVec n)`. -/
def bvUniv (n : Nat) : Finset (BitVec n) :=
  (Finset.univ : Finset (Fin (2 ^ n))).image BitVec.ofFin

/-- Bits 5 and 6 of a word. On an RREF coset these two bits distinguish the
four elements. -/
def rrefTag (x : u64) : Bool × Bool :=
  (x.getLsbD 5, x.getLsbD 6)

/-- First RREF generator. Bits 0–4 are 0, bits 5–6 are `10`, and bits 7–63
are the free parameter `u1`. -/
def rrefD1 (u1 : BitVec 57) : u64 :=
  (BitVec.ofNat 64 (1 + 4 * u1.toNat)) <<< 5

/-- Second RREF generator. Bits 0–4 are 0, bits 5–6 are `01`, and bits 7–63
are the free parameter `u2`. -/
def rrefD2 (u2 : BitVec 57) : u64 :=
  (BitVec.ofNat 64 (2 + 4 * u2.toNat)) <<< 5

/-- The 4-element coset `{a, a ⊕ D1, a ⊕ D2, a ⊕ D1 ⊕ D2}`. -/
def rrefCoset (a : u64) (u1 u2 : BitVec 57) : Finset u64 :=
  {a, a ^^^ rrefD1 u1, a ^^^ rrefD2 u2, a ^^^ (rrefD1 u1 ^^^ rrefD2 u2)}

/-- Even-even candidate: recover the low 6 bits from `o`, then fill bits 6–63
from the guess `g`. -/
def cand6 (chunkX chunkZ o : u64) (g : Nat) : u64 :=
  ((o ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)) &&& 63#64) |||
    (BitVec.ofNat 64 g <<< 6)

/-- Recover bits 0–4 of the world seed from the observation. Bits 0–3 of the
mask `16 * chunkX + 16 * chunkZ` are 0; bit 4 is `flip4`. -/
def recoverLow5 (flip4 : Bool) (o : u64) : u64 :=
  if flip4 then (o &&& 31#64) ^^^ 16#64 else o &&& 31#64

/-- Coset representative with bits 5–6 cleared and bits 7–63 taken from `hi`. -/
def cosetBase (flip4 : Bool) (o : u64) (hi : Nat) : u64 :=
  recoverLow5 flip4 o ||| (BitVec.ofNat 64 hi <<< 7)

/-- Two-evaluation decoder. Guess bit 0 chooses which pair of the coset to
try first; the remaining 57 guess bits choose the coset. Evaluate `f` on the
first two candidates and return the first match, or the leftover candidate. -/
def cosetDecode (f : u64 → u64) (flip4 : Bool) (u1 u2 : BitVec 57)
    (o : u64) (g : Fin (2 ^ 58)) : u64 :=
  let sel := g.val.testBit 0
  let a := cosetBase flip4 o (g.val / 2)
  let d1 := rrefD1 u1
  let d2 := rrefD2 u2
  let x1 := if sel then a ^^^ (d1 ^^^ d2) else a
  let x2 := x1 ^^^ d1
  let xf := x1 ^^^ d2
  if f x1 = o then x1 else if f x2 = o then x2 else xf
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
lemma decorationSeed_forward_circuit (chunkX chunkZ : u64) :
    ∃ c : LUTCircuit 64 64,
      c.program.cost affineLUTCost ≤ 31000 ∧
      ∀ w : u64,
        bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) =
          decorationSeed w chunkX chunkZ := sorry

lemma johnSeedTheorem_of_low5_forward_coset (f : u64 → u64) (flip4 : Bool)
    (hf_low : ∀ w : u64, ∀ j : Nat, j < 5 →
      ((f w).getLsbD j ^^ (decide (j = 4) && flip4)) = w.getLsbD j)
    (hc : ∃ c : LUTCircuit 64 64,
      c.program.cost affineLUTCost ≤ 31000 ∧
      ∀ w : u64,
        bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) = f w)
    (hu : ∃ u1 u2 : BitVec 57,
      ∀ a o : u64,
        ((rrefCoset a u1 u2).filter (fun x => f x = o)).card ≤ 2) :
    JohnSeedTheorem u64 u64 f DecorationCostClass 65536 ((2 : ℝ) ^ (58 : ℕ)) := sorry

lemma decorationSeed_triple_collision_bound (chunkX chunkZ : u64)
    (hodd : chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true) :
    ∑ o ∈ bvUniv 64,
      ((bvUniv 64).filter (fun w : u64 => decorationSeed w chunkX chunkZ = o)).card.choose 3 <
      2 ^ 114 := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
/-!
## Shared 2-adic fact

If `2^k` divides both coordinates, then
`decorationSeed w ^^^ (16 * chunkX + 16 * chunkZ)` agrees with `w` on the
low `k + 5` bits. Multiplying by an odd RNG output does not change those bits.
-/
lemma decorationSeed_xor_mask_mod (chunkX chunkZ w : u64) (k : Nat)
    (_hk : k + 5 ≤ 64) (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat) :
    (decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).toNat %
        2 ^ (k + 5) =
      w.toNat % 2 ^ (k + 5) := by
  exact decorationSeed_xor_mask_toNat_mod w chunkX chunkZ hx hz

lemma dvd_two_of_getLsbD_zero {x : u64} (h : x.getLsbD 0 = false) : 2 ^ 1 ∣ x.toNat := by
  rw [← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_false_iff_not] at h
  omega

/-!
## Even-even case

Both coordinates even ⇒ recover 6 bits ⇒ `N = 2^58`. The decoder is wiring
plus, if needed, a NOT of bit 5.
-/
lemma mask6_getLsbD (chunkX chunkZ : u64)
    (hx2 : 2 ^ 1 ∣ chunkX.toNat) (hz2 : 2 ^ 1 ∣ chunkZ.toNat) :
    ∀ j : Nat, j < 6 →
      ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j =
        (decide (j = 5) && (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)) := by
  intro j hj
  obtain ⟨x, hx'⟩ := hx2
  obtain ⟨z, hz'⟩ := hz2
  simp only [Nat.pow_one] at hx' hz'
  have hm : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 64 = 32 * ((x + z) % 2) := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, hx', hz']
    norm_num
    omega
  have hbit : ∀ (v : u64) (k : Nat), k < 6 → v.getLsbD k = (v.toNat % 64).testBit k := by
    intro v k hk
    have h1 : (v.toNat % 2 ^ 6).testBit k = v.getLsbD k := by
      rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
      simp [hk]
    simpa only [show (2 ^ 6 : Nat) = 64 by norm_num] using h1.symm
  have hcx : chunkX.getLsbD 1 = decide (x % 2 = 1) := by
    rw [← BitVec.testBit_toNat, hx', Nat.testBit_eq_decide_div_mod_eq,
      show (2 * x) / 2 ^ 1 = x by omega]
  have hcz : chunkZ.getLsbD 1 = decide (z % 2 = 1) := by
    rw [← BitVec.testBit_toNat, hz', Nat.testBit_eq_decide_div_mod_eq,
      show (2 * z) / 2 ^ 1 = z by omega]
  have hc : (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) = decide ((x + z) % 2 = 1) := by
    rw [hcx, hcz]
    rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one z with h2 | h2 <;>
    simp [h1, h2, Nat.add_mod]
  rw [hbit _ j hj, hm, hc]
  rcases Nat.mod_two_eq_zero_or_one (x + z) with h | h <;>
  · rw [h]
    interval_cases j <;> decide

lemma cand6_world (chunkX chunkZ w : u64)
    (hx2 : 2 ^ 1 ∣ chunkX.toNat) (hz2 : 2 ^ 1 ∣ chunkZ.toNat) :
    cand6 chunkX chunkZ (decorationSeed w chunkX chunkZ) (w.toNat / 64) = w := by
  have hl :
      (decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).toNat % 64 =
        w.toNat % 64 :=
    decorationSeed_xor_mask_mod chunkX chunkZ w 1 (by omega) hx2 hz2
  have hw := w.isLt
  dsimp only [cand6]
  generalize decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ) = X
    at hl ⊢
  apply BitVec.eq_of_toNat_eq
  have hlo : X.toNat &&& 63 = X.toNat % 2 ^ 6 := Nat.and_two_pow_sub_one_eq_mod _ 6
  have hhi : (w.toNat / 64 % 2 ^ 64) <<< 6 % 2 ^ 64 = 2 ^ 6 * (w.toNat / 64) := by
    rw [Nat.shiftLeft_eq]
    omega
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    hlo, hhi]
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))]
  omega

lemma cand6_getLsbD (chunkX chunkZ o : u64) (g j : Nat) (hj : j < 64)
    (hx2 : 2 ^ 1 ∣ chunkX.toNat) (hz2 : 2 ^ 1 ∣ chunkZ.toNat) :
    (cand6 chunkX chunkZ o g).getLsbD j =
      if j < 6 then
        (o.getLsbD j ^^ (decide (j = 5) && (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)))
      else
        g.testBit (j - 6) := by
  dsimp only [cand6]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases h : j < 6
  · have h63 : Nat.testBit 63 j = true := by interval_cases j <;> rfl
    rw [mask6_getLsbD chunkX chunkZ hx2 hz2 j h]
    simp [h63, h, hj]
  · have h63 : Nat.testBit 63 j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h63, h, hj, show j - 6 < 64 by omega]

lemma digitWidth_two_pow_58 : digitWidth [2 ^ 58] = 58 := by
  simp [digitWidth, Nat.clog_pow, -Nat.reducePow]

/-- Wire `j < 6` to observation bit `j`; wire `j ≥ 6` to guess bit `j - 6`. -/
def sel6 : Fin 64 → Fin (64 + digitWidth [2 ^ 58]) := fun j =>
  if j.val < 6 then Fin.castAdd _ ⟨j.val, by omega⟩
  else Fin.natAdd 64 ⟨j.val - 6, by rw [digitWidth_two_pow_58]; omega⟩

def wiring6 : LUTCircuit (64 + digitWidth [2 ^ 58]) 64 :=
  Cslib.Circuits.Circuit.wiring _ sel6

lemma wiring6_eval (o : u64) (g : Fin [2 ^ 58].prod) (j : Nat) (hj : j < 64) :
    wiring6.eval affineLUTInterp (inputWires [2 ^ 58] o g) ⟨j, hj⟩ =
      if j < 6 then o.getLsbD j else g.val.testBit (j - 6) := by
  dsimp only [wiring6]
  rw [Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
  by_cases h : j < 6
  · simp only [sel6, h, ↓reduceIte]
    exact Fin.append_left _ _ _
  · simp only [sel6, h, ↓reduceIte]
    rw [inputWires_natAdd, digitBits_singleton]

lemma cand6_concreteUFast (chunkX chunkZ : u64)
    (hx2 : 2 ^ 1 ∣ chunkX.toNat) (hz2 : 2 ^ 1 ∣ chunkZ.toNat) :
    ConcreteUFast u64 65536 (2 ^ 58) 64
      (fun o (g : Fin (2 ^ 58)) => cand6 chunkX chunkZ o g.val) := by
  have hidx : ∀ j (hj : j < 64), ((⟨j, hj⟩ : Fin 64) = 5) ↔ j = 5 := by
    intro j hj; simp [Fin.ext_iff]
  by_cases hc : (chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) = true
  · refine ⟨[2 ^ 58], by simp, ⟨(xorConstInto true (5 : Fin 64)).comp wiring6⟩, ?_, fun o g => ?_⟩
    · show ((xorConstInto true (5 : Fin 64)).comp wiring6).program.cost affineLUTCost ≤ 65536
      rw [Cslib.Circuits.Circuit.cost_comp]
      dsimp only [wiring6]
      rw [Cslib.Circuits.Circuit.cost_wiring]
      decide
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, dite_true]
      rw [cand6_getLsbD chunkX chunkZ _ _ j hj hx2 hz2, Fin.val_cast, hc,
        Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto true, Function.update_apply]
      simp only [hidx j hj]
      by_cases hj5 : j = 5
      · subst hj5
        have h5 : (5 : Fin 64) = ⟨5, by norm_num⟩ := rfl
        rw [h5, wiring6_eval]
        simp
      · simp only [hj5, ↓reduceIte, wiring6_eval]
        by_cases h : j < 6 <;> simp [h]
  · refine ⟨[2 ^ 58], by simp, ⟨wiring6⟩, ?_, fun o g => ?_⟩
    · show wiring6.program.cost affineLUTCost ≤ 65536
      dsimp only [wiring6]
      rw [Cslib.Circuits.Circuit.cost_wiring]
      omega
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, dite_true]
      simp only [Bool.not_eq_true] at hc
      rw [cand6_getLsbD chunkX chunkZ _ _ j hj hx2 hz2, Fin.val_cast, hc, wiring6_eval]
      simp

lemma decoration_seed_even_even (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = false) (hz : chunkZ.getLsbD 0 = false) :
    DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ)) := by
  have hx2 := dvd_two_of_getLsbD_zero hx
  have hz2 := dvd_two_of_getLsbD_zero hz
  have hfast := cand6_concreteUFast chunkX chunkZ hx2 hz2
  refine ⟨fun N decode => ConcreteUFast u64 65536 N 64 decode, rfl,
    2 ^ 58, by norm_num, by rw [Nat.cast_pow, Nat.cast_ofNat], ?_⟩
  exact ⟨{
    reconstruct := fun o g => cand6 chunkX chunkZ o g.val
    witness := fun w => ⟨w.toNat / 64, by have := w.isLt; omega⟩
    complete := fun w => cand6_world chunkX chunkZ w hx2 hz2
  }, hfast⟩

/-!
## Low 5 bits, odd case

If at least one coordinate is odd, `k = 0` still recovers bits 0–4. Bit 4 may
be flipped by `chunkX.getLsbD 0 ⊕ chunkZ.getLsbD 0`.
-/
lemma mask5_getLsbD (chunkX chunkZ : u64) :
    ∀ j : Nat, j < 5 →
      ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j =
        (decide (j = 4) && (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)) := by
  intro j hj
  have hm : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 =
      16 * ((chunkX.toNat + chunkZ.toNat) % 2) := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul]
    norm_num
    omega
  have hbit : ∀ (v : u64) (k : Nat), k < 5 → v.getLsbD k = (v.toNat % 32).testBit k := by
    intro v k hk
    rw [show (32 : Nat) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
    simp [hk]
  have hc : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) =
      decide ((chunkX.toNat + chunkZ.toNat) % 2 = 1) := by
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one chunkX.toNat with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one chunkZ.toNat with h2 | h2 <;>
    simp [h1, h2, Nat.add_mod]
  rw [hbit _ j hj, hm, hc]
  rcases Nat.mod_two_eq_zero_or_one (chunkX.toNat + chunkZ.toNat) with h | h <;>
  · rw [h]
    interval_cases j <;> decide

lemma decorationObs_low5 (chunkX chunkZ : u64) :
    ∀ w : u64, ∀ j : Nat, j < 5 →
      ((decorationObs chunkX chunkZ w).getLsbD j ^^
        (decide (j = 4) && (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0))) =
        w.getLsbD j := by
  intro w j hj
  have hl :
      (decorationSeed w chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).toNat % 32 =
        w.toNat % 32 :=
    decorationSeed_xor_mask_mod chunkX chunkZ w 0 (by omega) (Nat.one_dvd _) (Nat.one_dvd _)
  have hbit : ∀ (v : u64), v.getLsbD j = (v.toNat % 32).testBit j := by
    intro v
    rw [show (32 : Nat) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
    simp [hj]
  dsimp only [decorationObs]
  rw [← mask5_getLsbD chunkX chunkZ j hj, ← BitVec.getLsbD_xor, hbit, hl, ← hbit]

/-!
## RREF layout

`D1` has tag `(true, false)` and carries `u1` in bits 7–63. `D2` has tag
`(false, true)` and carries `u2`. The four span vectors therefore have four
distinct tags, so a tag determines the vector.
-/
lemma rrefTag_xor (x y : u64) :
    rrefTag (x ^^^ y) =
      ((rrefTag x).1 ^^ (rrefTag y).1, (rrefTag x).2 ^^ (rrefTag y).2) := by
  simp [rrefTag]

lemma rrefD1_bits (u1 : BitVec 57) :
    rrefTag (rrefD1 u1) = (true, false) ∧
      (∀ j : Nat, j < 57 → (rrefD1 u1).getLsbD (j + 7) = u1.getLsbD j) := by
  have htb : ∀ k : Nat, (1 + 4 * u1.toNat).testBit k =
      if k < 2 then (1 : Nat).testBit k else u1.toNat.testBit (k - 2) := by
    intro k
    rw [Nat.add_comm, show (4 : Nat) = 2 ^ 2 by norm_num]
    exact Nat.testBit_two_pow_mul_add u1.toNat (by norm_num : 1 < 2 ^ 2) k
  have h5 : (rrefD1 u1).getLsbD 5 = true := by
    rw [rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    simp [htb]
  have h6 : (rrefD1 u1).getLsbD 6 = false := by
    rw [rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    simp [htb]
    decide
  refine ⟨Prod.ext h5 h6, fun j hj => ?_⟩
  rw [rrefD1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  simp [show j + 7 < 64 by omega, show ¬(j + 7 < 5) by omega,
    show j + 7 - 5 = j + 2 by omega, show j + 2 < 64 by omega,
    htb, show ¬(j + 2 < 2) by omega, BitVec.testBit_toNat]

lemma rrefD2_bits (u2 : BitVec 57) :
    rrefTag (rrefD2 u2) = (false, true) ∧
      (∀ j : Nat, j < 57 → (rrefD2 u2).getLsbD (j + 7) = u2.getLsbD j) := by
  have htb : ∀ k : Nat, (2 + 4 * u2.toNat).testBit k =
      if k < 2 then (2 : Nat).testBit k else u2.toNat.testBit (k - 2) := by
    intro k
    rw [Nat.add_comm, show (4 : Nat) = 2 ^ 2 by norm_num]
    exact Nat.testBit_two_pow_mul_add u2.toNat (by norm_num : 2 < 2 ^ 2) k
  have h5 : (rrefD2 u2).getLsbD 5 = false := by
    rw [rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    simp [htb]
  have h6 : (rrefD2 u2).getLsbD 6 = true := by
    rw [rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    simp [htb]
    decide
  refine ⟨Prod.ext h5 h6, fun j hj => ?_⟩
  rw [rrefD2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  simp [show j + 7 < 64 by omega, show ¬(j + 7 < 5) by omega,
    show j + 7 - 5 = j + 2 by omega, show j + 2 < 64 by omega,
    htb, show ¬(j + 2 < 2) by omega, BitVec.testBit_toNat]

lemma rrefD1_inj {u1 u1' : BitVec 57} (h : rrefD1 u1 = rrefD1 u1') : u1 = u1' := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← (rrefD1_bits u1).2 j hj, ← (rrefD1_bits u1').2 j hj, h]

lemma rrefD2_inj {u2 u2' : BitVec 57} (h : rrefD2 u2 = rrefD2 u2') : u2 = u2' := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← (rrefD2_bits u2).2 j hj, ← (rrefD2_bits u2').2 j hj, h]

lemma xor_cancel_left (a u v : u64) : (a ^^^ u) ^^^ (a ^^^ v) = u ^^^ v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases u.getLsbD i <;> cases v.getLsbD i <;> rfl

lemma mem_rrefCoset {a x : u64} {u1 u2 : BitVec 57} :
    x ∈ rrefCoset a u1 u2 ↔
      x = a ∨ x = a ^^^ rrefD1 u1 ∨ x = a ^^^ rrefD2 u2 ∨
        x = a ^^^ (rrefD1 u1 ^^^ rrefD2 u2) := by
  simp [rrefCoset]

lemma rref_span_xor (d1 d2 u v : u64)
    (hu : u = 0 ∨ u = d1 ∨ u = d2 ∨ u = d1 ^^^ d2)
    (hv : v = 0 ∨ v = d1 ∨ v = d2 ∨ v = d1 ^^^ d2) :
    u ^^^ v = 0 ∨ u ^^^ v = d1 ∨ u ^^^ v = d2 ∨ u ^^^ v = d1 ^^^ d2 := by
  have hd12 : d1 ^^^ (d1 ^^^ d2) = d2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases d1.getLsbD i <;> cases d2.getLsbD i <;> rfl
  have hd21 : d2 ^^^ (d1 ^^^ d2) = d1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases d1.getLsbD i <;> cases d2.getLsbD i <;> rfl
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  · left; simp
  · right; left; simp
  · right; right; left; simp
  · right; right; right; simp
  · right; left; simp
  · left; simp
  · right; right; right; rfl
  · right; right; left; exact hd12
  · right; right; left; simp
  · right; right; right; exact BitVec.xor_comm _ _
  · left; simp
  · right; left; exact hd21
  · right; right; right; simp
  · right; right; left; rw [BitVec.xor_comm]; exact hd12
  · right; left; rw [BitVec.xor_comm]; exact hd21
  · left; simp

lemma xor_of_coset_mem {a x y : u64} {u1 u2 : BitVec 57}
    (hx : x ∈ rrefCoset a u1 u2) (hy : y ∈ rrefCoset a u1 u2) :
    x ^^^ y = 0 ∨ x ^^^ y = rrefD1 u1 ∨ x ^^^ y = rrefD2 u2 ∨
      x ^^^ y = rrefD1 u1 ^^^ rrefD2 u2 := by
  rw [mem_rrefCoset] at hx hy
  have hx' : ∃ v, (v = 0 ∨ v = rrefD1 u1 ∨ v = rrefD2 u2 ∨ v = rrefD1 u1 ^^^ rrefD2 u2) ∧
      x = a ^^^ v := by
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨rrefD1 u1, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨rrefD2 u2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨rrefD1 u1 ^^^ rrefD2 u2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have hy' : ∃ v, (v = 0 ∨ v = rrefD1 u1 ∨ v = rrefD2 u2 ∨ v = rrefD1 u1 ^^^ rrefD2 u2) ∧
      y = a ^^^ v := by
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨rrefD1 u1, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨rrefD2 u2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨rrefD1 u1 ^^^ rrefD2 u2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  obtain ⟨vx, hvx, rfl⟩ := hx'
  obtain ⟨vy, hvy, rfl⟩ := hy'
  rw [xor_cancel_left]
  exact rref_span_xor _ _ _ _ hvx hvy

/-- A span vector is determined by its tag: `(1,0)` is `D1`, `(0,1)` is `D2`. -/
lemma rref_span_eq_D1 {u1 u2 : BitVec 57} {v : u64}
    (hv : v = 0 ∨ v = rrefD1 u1 ∨ v = rrefD2 u2 ∨ v = rrefD1 u1 ^^^ rrefD2 u2)
    (htag : rrefTag v = (true, false)) : v = rrefD1 u1 := by
  have hD1 := (rrefD1_bits u1).1
  have hD2 := (rrefD2_bits u2).1
  rcases hv with rfl | rfl | rfl | rfl
  · simp [rrefTag] at htag
  · rfl
  · rw [hD2] at htag; cases htag
  · have : rrefTag (rrefD1 u1 ^^^ rrefD2 u2) = (true, true) := by
      rw [rrefTag_xor, hD1, hD2]; rfl
    rw [this] at htag; cases htag

lemma rref_span_eq_D2 {u1 u2 : BitVec 57} {v : u64}
    (hv : v = 0 ∨ v = rrefD1 u1 ∨ v = rrefD2 u2 ∨ v = rrefD1 u1 ^^^ rrefD2 u2)
    (htag : rrefTag v = (false, true)) : v = rrefD2 u2 := by
  have hD1 := (rrefD1_bits u1).1
  have hD2 := (rrefD2_bits u2).1
  rcases hv with rfl | rfl | rfl | rfl
  · simp [rrefTag] at htag
  · rw [hD1] at htag; cases htag
  · rfl
  · have : rrefTag (rrefD1 u1 ^^^ rrefD2 u2) = (true, true) := by
      rw [rrefTag_xor, hD1, hD2]; rfl
    rw [this] at htag; cases htag

lemma coset_xor_eq_D1 {a x y : u64} {u1 u2 : BitVec 57}
    (hx : x ∈ rrefCoset a u1 u2) (hy : y ∈ rrefCoset a u1 u2)
    (htag : rrefTag (x ^^^ y) = (true, false)) : x ^^^ y = rrefD1 u1 :=
  rref_span_eq_D1 (xor_of_coset_mem hx hy) htag

lemma coset_xor_eq_D2 {a x y : u64} {u1 u2 : BitVec 57}
    (hx : x ∈ rrefCoset a u1 u2) (hy : y ∈ rrefCoset a u1 u2)
    (htag : rrefTag (x ^^^ y) = (false, true)) : x ^^^ y = rrefD2 u2 :=
  rref_span_eq_D2 (xor_of_coset_mem hx hy) htag

lemma card_le_two_of_subset_pair {t : Finset u64} {x y : u64}
    (hsub : t ⊆ ({x, y} : Finset u64)) : t.card ≤ 2 :=
  (Finset.card_le_card hsub).trans ((Finset.card_insert_le x {y}).trans (by simp))

/-- Any 3-element subset of a coset contains a pair whose XOR has tag `(1,0)`,
hence recovers `D1`. The two such pairs are `{a, a⊕D1}` and `{a⊕D2, a⊕D3}`. -/
lemma exists_D1_pair {t : Finset u64} {a : u64} {u1 u2 : BitVec 57}
    (hsub : t ⊆ rrefCoset a u1 u2) (hcard : t.card = 3) :
    ∃ x ∈ t, ∃ y ∈ t, rrefTag (x ^^^ y) = (true, false) := by
  let e0 := a
  let e1 := a ^^^ rrefD1 u1
  let e2 := a ^^^ rrefD2 u2
  let e3 := a ^^^ (rrefD1 u1 ^^^ rrefD2 u2)
  have hpair : (e0 ∈ t ∧ e1 ∈ t) ∨ (e2 ∈ t ∧ e3 ∈ t) := by
    by_contra h
    simp only [not_or, not_and] at h
    have hsub2 : ∃ p q : u64, t ⊆ ({p, q} : Finset u64) := by
      by_cases h0 : e0 ∈ t
      · have h1 : e1 ∉ t := h.1 h0
        by_cases h2 : e2 ∈ t
        · have h3 : e3 ∉ t := h.2 h2
          refine ⟨e0, e2, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h1 | exact absurd hx h3
        · refine ⟨e0, e3, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h1 | exact absurd hx h2
      · by_cases h2 : e2 ∈ t
        · have h3 : e3 ∉ t := h.2 h2
          refine ⟨e1, e2, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h3
        · refine ⟨e1, e3, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h2
    rcases hsub2 with ⟨p, q, hpq⟩
    have := card_le_two_of_subset_pair hpq
    omega
  have hD1 := (rrefD1_bits u1).1
  rcases hpair with ⟨h0, h1⟩ | ⟨h2, h3⟩
  · refine ⟨e0, h0, e1, h1, ?_⟩
    have : e0 ^^^ e1 = rrefD1 u1 := by
      simp only [e0, e1]; rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [this, hD1]
  · refine ⟨e2, h2, e3, h3, ?_⟩
    have : e2 ^^^ e3 = rrefD1 u1 := by
      simp only [e2, e3]
      rw [xor_cancel_left]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases (rrefD1 u1).getLsbD i <;> cases (rrefD2 u2).getLsbD i <;> rfl
    rw [this, hD1]

/-- Any 3-element subset of a coset contains a pair whose XOR has tag `(0,1)`,
hence recovers `D2`. The two such pairs are `{a, a⊕D2}` and `{a⊕D1, a⊕D3}`. -/
lemma exists_D2_pair {t : Finset u64} {a : u64} {u1 u2 : BitVec 57}
    (hsub : t ⊆ rrefCoset a u1 u2) (hcard : t.card = 3) :
    ∃ x ∈ t, ∃ y ∈ t, rrefTag (x ^^^ y) = (false, true) := by
  let e0 := a
  let e1 := a ^^^ rrefD1 u1
  let e2 := a ^^^ rrefD2 u2
  let e3 := a ^^^ (rrefD1 u1 ^^^ rrefD2 u2)
  have hpair : (e0 ∈ t ∧ e2 ∈ t) ∨ (e1 ∈ t ∧ e3 ∈ t) := by
    by_contra h
    simp only [not_or, not_and] at h
    have hsub2 : ∃ p q : u64, t ⊆ ({p, q} : Finset u64) := by
      by_cases h0 : e0 ∈ t
      · have h2 : e2 ∉ t := h.1 h0
        by_cases h1 : e1 ∈ t
        · have h3 : e3 ∉ t := h.2 h1
          refine ⟨e0, e1, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h2 | exact absurd hx h3
        · refine ⟨e0, e3, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h2 | exact absurd hx h1
      · by_cases h1 : e1 ∈ t
        · have h3 : e3 ∉ t := h.2 h1
          refine ⟨e2, e1, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h3
        · refine ⟨e2, e3, fun x hx => ?_⟩
          have := hsub hx
          simp only [rrefCoset, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx h0 | exact absurd hx h1
    rcases hsub2 with ⟨p, q, hpq⟩
    have := card_le_two_of_subset_pair hpq
    omega
  have hD2 := (rrefD2_bits u2).1
  rcases hpair with ⟨h0, h2⟩ | ⟨h1, h3⟩
  · refine ⟨e0, h0, e2, h2, ?_⟩
    have : e0 ^^^ e2 = rrefD2 u2 := by
      simp only [e0, e2]; rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [this, hD2]
  · refine ⟨e1, h1, e3, h3, ?_⟩
    have : e1 ^^^ e3 = rrefD2 u2 := by
      simp only [e1, e3]
      rw [xor_cancel_left]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases (rrefD1 u1).getLsbD i <;> cases (rrefD2 u2).getLsbD i <;> rfl
    rw [this, hD2]

/-- A 3-element subset of a coset determines the RREF pair `(u1, u2)`. -/
lemma rref_pair_unique {t : Finset u64} {a a' : u64} {p p' : BitVec 57 × BitVec 57}
    (hsub : t ⊆ rrefCoset a p.1 p.2) (hsub' : t ⊆ rrefCoset a' p'.1 p'.2)
    (hcard : t.card = 3) : p = p' := by
  obtain ⟨x, hx, y, hy, htag⟩ := exists_D1_pair hsub hcard
  have hu1 : p.1 = p'.1 :=
    rrefD1_inj ((coset_xor_eq_D1 (hsub hx) (hsub hy) htag).symm.trans
      (coset_xor_eq_D1 (hsub' hx) (hsub' hy) htag))
  obtain ⟨x', hx', y', hy', htag'⟩ := exists_D2_pair hsub hcard
  have hu2 : p.2 = p'.2 :=
    rrefD2_inj ((coset_xor_eq_D2 (hsub hx') (hsub hy') htag').symm.trans
      (coset_xor_eq_D2 (hsub' hx') (hsub' hy') htag'))
  exact Prod.ext hu1 hu2

lemma mem_bvUniv {n : Nat} (x : BitVec n) : x ∈ bvUniv n := by
  simp only [bvUniv, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨x.toFin, by simp⟩

lemma card_bvUniv (n : Nat) : (bvUniv n).card = 2 ^ n := by
  rw [bvUniv, Finset.card_image_of_injective _ (fun a b h => by
    simpa using congrArg BitVec.toFin h)]
  simp

/-!
## Pigeonhole

Each colliding triple kills at most one RREF pair. If there are fewer than
`2^114` such triples, some pair has no 3-way coset collision.
-/
/-- If fewer triples than RREF pairs, and each bad pair is witnessed by a
unique triple, some pair is good. -/
lemma exists_good_pair_of_inj
    (U : Finset (BitVec 57 × BitVec 57)) (T : Finset (Finset u64))
    (P : BitVec 57 × BitVec 57 → Prop)
    (hT_lt : T.card < U.card)
    (hbad_wit : ∀ p, P p → ∃ t ∈ T, t.card = 3 ∧ ∃ a : u64, t ⊆ rrefCoset a p.1 p.2) :
    ∃ p ∈ U, ¬ P p := by
  classical
  let Bad : Finset (BitVec 57 × BitVec 57) := U.filter P
  let pick : BitVec 57 × BitVec 57 → Finset u64 := fun p =>
    if hp : P p then (hbad_wit p hp).choose else ∅
  have hBad_le : Bad.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro p hp
      have hpP : P p := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact Finset.mem_coe.mpr (by
        simpa only [pick, hpP, ↓reduceDIte] using (hbad_wit p hpP).choose_spec.1)
    · intro p hp q hq heq
      have hpP : P p := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hqP : P q := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      have hspecp := (hbad_wit p hpP).choose_spec
      have hspecq := (hbad_wit q hqP).choose_spec
      simp only [pick, hpP, hqP, ↓reduceDIte] at heq
      rcases hspecp.2.2 with ⟨a, ha⟩
      rcases hspecq.2.2 with ⟨a', ha'⟩
      rw [← heq] at ha'
      exact rref_pair_unique ha ha' hspecp.2.1
  have hBad_lt : Bad.card < U.card := lt_of_le_of_lt hBad_le hT_lt
  obtain ⟨p, hpU, hpNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
  exact ⟨p, hpU, fun hpP => hpNotBad (Finset.mem_filter.mpr ⟨hpU, hpP⟩)⟩

lemma exists_good_rref_subspace_of_triple_bound (f : u64 → u64)
    (htriple :
      ∑ o ∈ bvUniv 64,
        ((bvUniv 64).filter (fun w : u64 => f w = o)).card.choose 3 <
        2 ^ 114) :
    ∃ u1 u2 : BitVec 57,
      ∀ a o : u64,
        ((rrefCoset a u1 u2).filter (fun x => f x = o)).card ≤ 2 := by
  classical
  let U : Finset (BitVec 57 × BitVec 57) := bvUniv 57 ×ˢ bvUniv 57
  have hU_card : U.card = 2 ^ 114 := by
    dsimp only [U]
    rw [Finset.card_product, card_bvUniv]
    norm_num
  let T : Finset (Finset u64) :=
    (bvUniv 64).biUnion (fun o => ((bvUniv 64).filter (fun w => f w = o)).powersetCard 3)
  have hT_lt : T.card < U.card := by
    have hle : T.card ≤ ∑ o ∈ bvUniv 64,
        ((bvUniv 64).filter (fun w => f w = o)).card.choose 3 := by
      dsimp only [T]
      refine (Finset.card_biUnion_le).trans ?_
      exact Finset.sum_le_sum fun o _ => (Finset.card_powersetCard 3 _).le
    rw [hU_card]
    exact lt_of_le_of_lt hle htriple
  have hbad_wit : ∀ p : BitVec 57 × BitVec 57,
      (∃ a o : u64, 3 ≤ ((rrefCoset a p.1 p.2).filter (fun x => f x = o)).card) →
      ∃ t ∈ T, t.card = 3 ∧ ∃ a : u64, t ⊆ rrefCoset a p.1 p.2 := by
    rintro p ⟨a, o, hge⟩
    obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨t, ?_, htcard, a, fun x hx => (Finset.mem_filter.mp (htsub hx)).1⟩
    dsimp only [T]
    rw [Finset.mem_biUnion]
    refine ⟨o, mem_bvUniv o, ?_⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨mem_bvUniv x, (Finset.mem_filter.mp (htsub hx)).2⟩,
      htcard⟩
  obtain ⟨p, _, hpNotBad⟩ := exists_good_pair_of_inj U T
    (fun p => ∃ a o : u64, 3 ≤ ((rrefCoset a p.1 p.2).filter (fun x => f x = o)).card)
    hT_lt hbad_wit
  refine ⟨p.1, p.2, fun a o => ?_⟩
  by_contra hgt
  exact hpNotBad ⟨a, o, by omega⟩

/-!
## Combine

Even-even is the 6-bit recovery above. Otherwise: low 5 bits, a good RREF
pair from the triple bound, a cheap forward circuit, and the 2-evaluation
decoder.
-/
theorem decoration_seed_whitebox_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (58 : ℕ)) :=
by
  intro chunkX chunkZ
  by_cases heven : chunkX.getLsbD 0 = false ∧ chunkZ.getLsbD 0 = false
  · exact decoration_seed_even_even chunkX chunkZ heven.1 heven.2
  · have hodd : chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true := by
      cases hx : chunkX.getLsbD 0 <;> cases hz : chunkZ.getLsbD 0 <;> simp_all
    have hu := exists_good_rref_subspace_of_triple_bound
      (decorationObs chunkX chunkZ)
      (decorationSeed_triple_collision_bound chunkX chunkZ hodd)
    exact johnSeedTheorem_of_low5_forward_coset
      (decorationObs chunkX chunkZ)
      (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)
      (decorationObs_low5 chunkX chunkZ)
      (decorationSeed_forward_circuit chunkX chunkZ)
      hu
-- [END_PROOF]
