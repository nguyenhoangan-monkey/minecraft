module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas

open Cslib.Circuits

/-!
# `example_1_0`

The main theorem `example_1_0` (`¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)`)
is proved at the bottom of this file. The six supporting lemmas are proved here:

1. `digitWidth_of_prod_eq_two_pow` — if the mixed-radix bases multiply to `2^M`, the encoding uses exactly `M` bits.
2. `digitBits_allOnes_forcing` — an all-ones pattern on `M` encoded bits cannot also set a bit outside that set when the width is at least `M + 2`.
3. `decorationSeed_empirical_props` — the 64 test seeds and the dual-basis certificate for `decorationSeed · 1 0`.
4. `obsOnly_gate_bounds` — syntactic wire-support bounds and the 1/2/3-gate obs-only classification.
5. `mixed_regime_card58_impossible` — Subregime A and Cases B1, B2, B3.
6. `mixed_regime_card57_impossible` — all 3 gates are mixed `xor` gates using extra guess wires.

(`concreteUFast_gf2Fast` is `public` in `Minecraft.Computability.Unranker` and reused directly,
and `gf2InnerProduct` / `gf2Dot_*` are reused from `Minecraft.Computability.CircuitIR`.)

## Reference & guardrails
- Full informal proofs, adversarial edge-case checks, and Python verification scripts live at:
  `runs/Slop/nodes/example_1_0/scratch/blueprint.md`
- **Never use `native_decide`** (adds the `Lean.ofReduceBool` axiom); use pure kernel `decide`
  (chunked into batches of 8–16 seeds if needed, with `set_option maxRecDepth 100000` if needed,
  matching `Minecraft/Decoration/Naive.lean`).
- **Never call `bv_decide` on raw 64-bit multiplications** inside `decorationSeed`.
- Verify with `lake build Minecraft.Slop` and
  `#print axioms example_1_0`.
-/

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

/-- A number smaller than `2^e` has every bit at position `≥ e` clear. -/
lemma ofNat_getLsbD_false_of_lt_two_pow {w n k e : ℕ} (hn : n < 2 ^ e) (hk : e ≤ k) :
    (BitVec.ofNat w n).getLsbD k = false := by
  rw [BitVec.getLsbD_ofNat,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hk)),
    Bool.and_false]

/-- Complementing a small number sets every bit at position `≥ e` (within width `w`). -/
lemma allOnes_xor_ofNat_getLsbD_true {w n k e : ℕ} (hk : k < w) (hn : n < 2 ^ e) (he : e ≤ k) :
    (BitVec.allOnes w ^^^ BitVec.ofNat w n).getLsbD k = true := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
    ofNat_getLsbD_false_of_lt_two_pow hn he]
  simp [hk]

/-- On the 64 test seeds, bits `≥ 5` record whether the seed is in the upper half. -/
lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
  unfold seed64
  split_ifs with h
  · rw [ofNat_getLsbD_false_of_lt_two_pow (e := 5) (by norm_num; omega) hk5]
    simp [show ¬ 32 ≤ r.val by omega]
  · rw [allOnes_xor_ofNat_getLsbD_true hk (e := 5) (by norm_num; omega) hk5]
    simp [show 32 ≤ r.val by omega]

structure DecObsProps (obs : u64 → u64) : Prop where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  not_zero_B0_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true
  not_one_B1_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false
  not_one_B0_hi16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 (16 + r.val))).getLsbD i.val = false
  ne_w4_B0 : ∀ i : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val ≠ (BitVec.ofNat 64 r.val).getLsbD 4
  pair_not_imp_hi : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_not_imp_w4 : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_and_not_zero_B0 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
    (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Wire.gate r) ∧ ¬wireUsesGuess c (Wire.gate r))

def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Wire.gate r) ∧ ¬wireUsesGuess c (Wire.gate r))

def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Wire.gate r) ∧ wireUsesGuess c (Wire.gate r))

def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Wire.gate r) ∧ wireUsesGuess c (Wire.gate r))

def S_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k))

def S_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    ¬wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def S_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k : Fin 64, c.outputs k = Wire.input (Fin.natAdd 64 j))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w


/--
If a product of two naturals is a power of two, each factor is a power of two
and the exponents add. This is the unique factorization of `2 ^ M`.
-/
lemma two_pow_factor_of_mul_eq {r P M : ℕ} (h : r * P = 2 ^ M) :
    ∃ a b : ℕ, r = 2 ^ a ∧ P = 2 ^ b ∧ a + b = M := by
  obtain ⟨a, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h)
  obtain ⟨b, -, hP⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h)
  refine ⟨a, b, hr, hP, ?_⟩
  apply Nat.pow_right_injective (le_refl 2)
  simp only [pow_add, ← hr, ← hP, h]

/--
If the mixed-radix bases multiply to `2^M`, the encoding uses exactly `M` bits:
each base is itself a power of two, and `Nat.clog 2 (2^a) = a`.
-/
lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := by
  induction rs generalizing M with
  | nil =>
    have h1 : (2 : ℕ) ^ M = 1 := by simpa using h.symm
    rcases Nat.pow_eq_one.mp h1 with h2 | h2
    · omega
    · simp [digitWidth, h2]
  | cons r rs ih =>
    obtain ⟨a, b, hr, hP, hab⟩ := two_pow_factor_of_mul_eq (by simpa [List.prod_cons] using h)
    subst hr
    show Nat.clog 2 (2 ^ a) + digitWidth rs = M
    rw [Nat.clog_pow 2 a (by norm_num), ih b hP, hab]


/--
A natural with `k` one-bits among its low `c` bits is at least `2 ^ k − 1`,
so `2 ^ k ≤ (d % 2 ^ c) + 1`. The bound is proved by peeling the highest of
those `c` bits.
-/
lemma two_pow_card_testBit_le (c d : ℕ) :
    2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤
      d % 2 ^ c + 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hsplit :
        (Finset.univ.filter (fun i : Fin (c + 1) => d.testBit i.val = true)).card =
          (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card +
            (if d.testBit c = true then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp
    have hk : (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤ c := by
      simpa using Finset.card_le_univ
        (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true))
    have hpow : 2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤
        2 ^ c :=
      Nat.pow_le_pow_right (by norm_num) hk
    have hmod : d % 2 ^ (c + 1) = d % 2 ^ c + 2 ^ c * (d / 2 ^ c % 2) := Nat.mod_pow_succ
    have hbit : d.testBit c = decide (d / 2 ^ c % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    rw [hsplit, hmod]
    rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ c) with h | h
    · rw [hbit, h]
      simpa using ih
    · rw [hbit, h]
      simp only [decide_true, ite_true, mul_one, pow_succ]
      omega

/--
If `d < r` and `k` is the number of one-bits of `d` among its low `clog 2 r`
bits, then `2 ^ k ≤ r`. If moreover `k < clog 2 r`, the inequality is strict:
a missing bit forces `2 ^ k < r` by the defining property of `clog`.
-/
lemma digit_two_pow_card_testBit_bound (r d : ℕ) (hd : d < r) :
    2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧
      ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < Nat.clog 2 r →
        2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < r) := by
  refine ⟨?_, fun hk => (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hk⟩
  have h1 := two_pow_card_testBit_le (Nat.clog 2 r) d
  have h2 : d % 2 ^ (Nat.clog 2 r) ≤ d := Nat.mod_le _ _
  omega

/--
The one-bits of a mixed-radix encoding split into the head digit's bits and
the tail encoding's bits. This is the counting form of
`digitBits_cons_castAdd` / `digitBits_cons_natAdd`.
-/
lemma digitBits_trueBits_card_cons (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod) :
    (Finset.univ.filter
        (fun e : Fin (digitWidth (r :: rs)) => digitBits (r :: rs) g e = true)).card =
      (Finset.univ.filter
          (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card +
        (Finset.univ.filter
          (fun j : Fin (digitWidth rs) =>
            digitBits rs (Fin.modNat (m := r) g) j = true)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  have := Fin.sum_univ_add (a := Nat.clog 2 r) (b := digitWidth rs)
    (fun e => if digitBits (r :: rs) g e = true then 1 else 0)
  refine this.trans ?_
  simp only [digitBits_cons_castAdd, digitBits_cons_natAdd]

/--
Let `s` be the number of `true` bits of `digitBits rs g`. Then `2 ^ s ≤ rs.prod`,
and the inequality is strict whenever some encoded bit is `false`. Each digit
`d < r` with `k` one-bits contributes a factor `2 ^ k ≤ r`, and a zero bit in
any digit makes that factor strict.
-/
lemma digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
    2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
        ≤ rs.prod ∧
      ((Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < digitWidth rs →
        2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < rs.prod) := by
  induction rs with
  | nil =>
    have h0 : (Finset.univ.filter
        (fun e : Fin (digitWidth []) => digitBits [] g e = true)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)
    rw [h0]
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons r rs ih =>
    have hg : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := by
      rcases Nat.eq_zero_or_pos rs.prod with h | h
      · rw [h] at hg; simp at hg
      · exact h
    have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
    have hsplit := digitBits_trueBits_card_cons r rs g
    obtain ⟨hh1, hh2⟩ := digit_two_pow_card_testBit_bound r (g.val / rs.prod) hd
    obtain ⟨ht1, ht2⟩ := ih (Fin.modNat (m := r) g)
    have hW : digitWidth (r :: rs) = Nat.clog 2 r + digitWidth rs := rfl
    have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
    rw [hsplit, pow_add]
    refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
    refine lt_of_lt_of_eq ?_ hprod.symm
    rcases Nat.lt_or_ge
        (Finset.univ.filter
          (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card
        (Nat.clog 2 r) with h | h
    · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
    · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr

/--
If `|J| = M` and `rs.prod ≤ 2^{M+1}`, then either the encoding is at most `M+1`
bits wide, or any guess that sets every bit of `J` must leave every bit outside
`J` clear. A guess with `M+1` or more one-bits would force `rs.prod ≥ 2^{M+1}`,
and equality with width `≥ M+2` is impossible because a missing encoded bit
makes the support bound strict.
-/
lemma digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false := by
  by_cases hW : digitWidth rs ≤ M + 1
  · exact Or.inl hW
  right
  intro g hg e he
  by_contra hbit
  have hbit' : digitBits rs g e = true := by simpa using hbit
  obtain ⟨h1, h2⟩ := digitBits_support_bound rs g
  set S := Finset.univ.filter (fun x : Fin (digitWidth rs) => digitBits rs g x = true) with hS
  have hsub : insert e J ⊆ S := by
    rw [Finset.insert_subset_iff]
    refine ⟨by simp [hS, hbit'], fun j hj => by simp [hS, hg j hj]⟩
  have hcardS : M + 1 ≤ S.card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem he, hcard] at this
    exact this
  rcases Nat.lt_or_ge (M + 1) S.card with h | h
  · -- At least `M + 2` one-bits would force `rs.prod ≥ 2 ^ (M + 2)`.
    have hp : 2 ^ (M + 2) ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) h
    have hp2 : 2 ^ (M + 1) < 2 ^ (M + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · -- Exactly `M + 1` one-bits, with width `≥ M + 2`, makes the support bound strict.
    have heq : S.card = M + 1 := by omega
    have := h2 (by omega)
    rw [heq] at this
    omega

/-- Precomputed outputs `decorationSeed (seed64 r) 1 0` for `r = 0, ..., 63`. -/
def obsTable : Vector u64 64 := #v[
  0xa2ca487ccbc22d70#64, 0x1a7acb25988f2031#64, 0xb9029ab86e03caf2#64, 0x3244ef938e0877d3#64,
  0xc5cab0f7b09e01d4#64, 0x052afa155a9af4f5#64, 0x79d66ac581442e36#64, 0xa110cf8a48606d57#64,
  0xbf748c1d9d462418#64, 0xca0a42aec704fc59#64, 0x8994ffb9af7b0eba#64, 0x00bcd488fa6b57fb#64,
  0x25fc2626027a909c#64, 0xa36390267e3beb9d#64, 0x975a92b0e69352de#64, 0x0bea66823d9c3b3f#64,
  0x96e84b78196c64c0#64, 0xb5bec11394ff9481#64, 0x289ceb2a341c32e2#64, 0xd076f252aa2f85c3#64,
  0xae2311d03951de44#64, 0x3b49a917c14c5ba5#64, 0xe90c493ea4a9fd66#64, 0x70878e87e04318e7#64,
  0x4d3fd27ec46dce28#64, 0x74b024dabf7eabc9#64, 0xb73500673334a50a#64, 0xb95b8146f0cc65ab#64,
  0x00eab765dd80382c#64, 0x301cebeedf8227ed#64, 0xf508a539c55f294e#64, 0x6ea258fc642f320f#64,
  0x86924210c0dd642f#64, 0x8c9284be7f0acd2e#64, 0x49a55a7fb6eba0cd#64, 0x2ba9aa3029145aac#64,
  0xe323dfc57a9ea0ab#64, 0x5f818c9dee3751aa#64, 0x3f713cb54cdcf6e9#64, 0xa010fd05b1a56d68#64,
  0xf38cd2dff28514a7#64, 0x6ed932c772c2fb06#64, 0xfcadfce9182ca485#64, 0xba0e2323dcc303c4#64,
  0xd72eb50f1fa38863#64, 0xff6086f6d2e905a2#64, 0x898bdf8de690c421#64, 0x305835ca6d2c28e0#64,
  0x01dbff45dcd1f9bf#64, 0x5b44a05d31e2b7de#64, 0xf5123e072805fc9d#64, 0x2c655e2e3c28349c#64,
  0xa6e1461095b0d45b#64, 0xbe4484f5c0fc6e1a#64, 0xf6b6dd4c13fd1a39#64, 0xcde1cefdae4a8578#64,
  0x1e1a8dafb8977ef7#64, 0x2eb000002d374416#64, 0x35e9d0ad6b5bdab5#64, 0x23103565f5a92714#64,
  0x42446519561e32b3#64, 0x6ca8df1657505cd2#64, 0xd13e3270def7b5f1#64, 0xff8ff0aedf20a330#64
]

/-- Explicit 64×64 GF(2) inverse rows for pivot columns `[0..61, 63, 64]` of `[obsTable, 1, v_hi]`. -/
def dualRows : Vector u64 64 := #v[
  0x1e660dc4a1f290b2#64, 0x8618758e9640ee6b#64, 0x0623d29f715ca1ed#64, 0x535bbfd09ca675cf#64,
  0x5a73723c9f2adf40#64, 0xad394cda9b6d6c19#64, 0xa0e0b9b700b38a22#64, 0xbeef185191f6f12b#64,
  0x3699f989d1107385#64, 0xa9b0ec107e8daf5e#64, 0xa0e9b72ddd7140d7#64, 0xd7f602356ebb641a#64,
  0x8b2432d61f80f57b#64, 0x1e42fa632118a969#64, 0xd636d872ae2fd065#64, 0x4af34d917cb77480#64,
  0x3aea72306906cb21#64, 0xa109a9e0d72007dd#64, 0x6ecdcddc8172226c#64, 0x30a6d363fafba6f0#64,
  0xbbc2aa9f2d5c8536#64, 0x678714c2d317fc5b#64, 0x30143b1b2c6fa2a7#64, 0x8e9a4f4dbd86ff53#64,
  0xdfda231b5ff440fd#64, 0x0ed99105b36ac987#64, 0xaa2b9ebec029c565#64, 0x57574b4df13dacc3#64,
  0x33d2f21fe74d2f4a#64, 0x972e8b94293648c2#64, 0xf1226f67530d49a5#64, 0x307dd03b9d20f984#64,
  0xc3730ae2176325b4#64, 0x61069052d6148d83#64, 0x90c92ae3cce72f0d#64, 0x220c7706c57df018#64,
  0x45336233846e30a8#64, 0xb232519ad1d08f06#64, 0x0bcea1b0104952d0#64, 0x3d08c1191a1c6e75#64,
  0xd783f70324c77000#64, 0x545785f93f9ef1c7#64, 0x6723834faffc93b7#64, 0x484eba83d4c557d3#64,
  0x19d9f2a0ad3c0974#64, 0x47ba381a7a9dfddd#64, 0x994810d3d274d9a1#64, 0x2c431ad10cabfb1f#64,
  0x38b51a449c94a26e#64, 0x7cd56e9fa2c560de#64, 0x37e577031a5dc9eb#64, 0xffaa163a3f262299#64,
  0x6a84cd95646f6458#64, 0x931b95ae017e66e8#64, 0xedf9dc8262781ccd#64, 0x436bc455b6fa65e1#64,
  0x1a47075733c38a35#64, 0xe9aa065258780a0e#64, 0xaa1f3e37dc45231e#64, 0xd00810c34c41eb63#64,
  0xff2168bd136fd586#64, 0x3d3ac04d67290d48#64, 0x109472011f82d6a4#64, 0x26071bdaf11f5e7a#64
]

/-- Dual-basis coordinates of non-pivot column 62 (popcount 28; total nullspace weight 29). -/
def u62Cert : u64 := 0x213b40f2cde1868a#64

/-- Dual-basis coordinates of non-pivot column 65 (popcount 36; total weight 37; XOR with `u62Cert` is `0xdcc0f2f3ca38c9b6#64`, popcount 34, total weight 36). -/
def u65Cert : u64 := 0xfdfbb20107d94f3c#64

/-- The column `v_hi` of the test matrix: bit `r` is set exactly when `32 ≤ r`. -/
def obsVHi : u64 := 0xffffffff00000000#64

/-- What the dual row `dualRows[j]` extracts from the 64 table columns: the unit
vector of the pivot column `j` (for `j < 62`), of column `63` (for `j = 62`),
and nothing for `j = 63`, whose pivot is the all-ones column. -/
def obsDualPiv (j : Fin 64) : u64 :=
  if j.val < 62 then BitVec.twoPow 64 j.val
  else if j.val = 62 then BitVec.twoPow 64 63 else 0#64

/-- XOR of the table rows `obsTable[r]` selected by the bits of `d`, over `r < k`. -/
def obsRowComb (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => obsRowComb d k ^^^
      (if h : k < 64 then (if d.getLsbD k then obsTable[k] else 0#64) else 0#64)

/-! ## The 64 concrete evaluations, in batches of 16 seeds -/

/-- The seed index `base + r` of a 16-wide batch. -/
def obsBatchIdx (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma obsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 0 (by decide) r)) =
      obsTable[obsBatchIdx 0 (by decide) r] := by
  intro r
  fin_cases r <;> decide

lemma obsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 16 (by decide) r)) =
      obsTable[obsBatchIdx 16 (by decide) r] := by
  intro r
  fin_cases r <;> decide

lemma obsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 32 (by decide) r)) =
      obsTable[obsBatchIdx 32 (by decide) r] := by
  intro r
  fin_cases r <;> decide

lemma obsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 48 (by decide) r)) =
      obsTable[obsBatchIdx 48 (by decide) r] := by
  intro r
  fin_cases r <;> decide

/-- The only place `decorationSeed` is evaluated: each of the 64 test seeds
matches the corresponding `obsTable` entry. -/
lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = obsBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [obsBatchIdx])
    rw [hr]
    exact obsTable_eq_00_16 ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = obsBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [obsBatchIdx]; omega)
      rw [hr]
      exact obsTable_eq_16_32 ⟨r.val - 16, by omega⟩
    · by_cases h48 : r.val < 48
      · have hr : r = obsBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact obsTable_eq_32_48 ⟨r.val - 32, by omega⟩
      · have hr : r = obsBatchIdx 48 (by decide) ⟨r.val - 48, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact obsTable_eq_48_64 ⟨r.val - 48, by omega⟩

lemma seed64_of_lt32 (r : Fin 64) (hr : r.val < 32) :
    BitVec.ofNat 64 r.val = seed64 r := by
  simp [seed64, hr]

lemma seed64_of_ge32 (r : Fin 64) (hr : 32 ≤ r.val) :
    BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r := by
  simp [seed64, show ¬ r.val < 32 by omega]

/-! ## Low five bits, from the 2-adic mask identity at `k = 0` -/

/-- At chunk `(1, 0)` the mask is `16`, so bits `0..4` of
`decorationSeed w 1 0 ^^^ 16` equal those of `w`. -/
lemma decorationObs_xor16_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    ((decorationObs 1 0 w).getLsbD j ^^ (16#64 : u64).getLsbD j) = w.getLsbD j := by
  have h := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hm : (16 * 1 + 16 * 0 : u64) = 16#64 := by decide
  rw [hm] at h
  have hb := congrArg (fun v => v.getLsbD j) h
  have hj5 : j < 0 + 5 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true,
    Bool.true_and] at hb
  exact hb

lemma mask16_getLsbD : ∀ j : Fin 5, (16#64 : u64).getLsbD j.val = decide (j.val = 4) := by
  decide

lemma decorationObs_low_lt4 (w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs 1 0 w).getLsbD j = w.getLsbD j := by
  have h := decorationObs_xor16_low5 w j (by omega)
  have hb := mask16_getLsbD ⟨j, by omega⟩
  simp only [show j ≠ 4 by omega, decide_false] at hb
  rw [hb, Bool.xor_false] at h
  exact h

lemma decorationObs_low_eq4 (w : u64) :
    (decorationObs 1 0 w).getLsbD 4 = !(w.getLsbD 4) := by
  have h := decorationObs_xor16_low5 w 4 (by omega)
  have hb := mask16_getLsbD ⟨4, by omega⟩
  simp only [decide_true] at hb
  rw [hb, Bool.xor_true] at h
  rw [← h, Bool.not_not]

/-! ## Finite table facts, checked on `obsTable` -/

/--
OR the rows of `xs` that satisfy `p`, after transforming each selected row by
`f`. A set bit of the result is a bit witnessed by some selected row, so one
pass over the table replaces a nested `∀ i, ∃ r` search.
-/
def orMaskList (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) : ℕ → List u64 → u64
  | _, [] => 0#64
  | r, x :: xs =>
    if p r x then f r x ||| orMaskList p f (r + 1) xs else orMaskList p f (r + 1) xs

lemma exists_of_getLsbD_orMaskList (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (i : ℕ) (r : ℕ) (xs : List u64)
    (h : (orMaskList p f r xs).getLsbD i = true) :
    ∃ (k : ℕ) (x : u64), xs[k]? = some x ∧ p (r + k) x = true ∧
      (f (r + k) x).getLsbD i = true := by
  induction xs generalizing r with
  | nil => simp [orMaskList] at h
  | cons x xs ih =>
    cases hp : p r x
    · simp only [orMaskList, hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) h
      refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
      · rw [show r + (k + 1) = r + 1 + k by omega]
        exact hp'
      · rw [show r + (k + 1) = r + 1 + k by omega]
        exact hf'
    · simp only [orMaskList, hp, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] at h
      rcases h with hx | hrest
      · exact ⟨0, x, by simp, by simpa using hp, by simpa using hx⟩
      · obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) hrest
        refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hp'
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hf'

lemma obsTable_toList_length : obsTable.toList.length = 64 := by
  decide

lemma obsTable_toList_getElem? :
    ∀ k : Fin 64, obsTable.toList[k.val]? = some obsTable[k] := by
  decide

lemma exists_of_orMask_eq_allOnes (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (h : orMaskList p f 0 obsTable.toList = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r.val obsTable[r] = true ∧
      (f r.val obsTable[r]).getLsbD i.val = true := by
  have hi : (orMaskList p f 0 obsTable.toList).getLsbD i.val = true := by
    rw [h, BitVec.getLsbD_allOnes]
    simp [i.isLt]
  obtain ⟨k, x, hget, hp, hf⟩ := exists_of_getLsbD_orMaskList p f i.val 0 obsTable.toList hi
  have hk64 : k < 64 := by
    by_contra hge
    have hnone : obsTable.toList[k]? = none :=
      List.getElem?_eq_none (by rw [obsTable_toList_length]; omega)
    rw [hnone] at hget
    cases hget
  have hx : x = obsTable[(⟨k, hk64⟩ : Fin 64)] :=
    Option.some.inj (hget.symm.trans (obsTable_toList_getElem? ⟨k, hk64⟩))
  subst hx
  exact ⟨⟨k, hk64⟩, by simpa using hp, by simpa using hf⟩


lemma seed64_getLsbD_4 :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := by
  decide

lemma obsTable_mask_not_imp_hi :
    ∀ l : Fin 64,
      orMaskList (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r)) (fun _ x => ~~~x)
        0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

lemma obsTable_mask_not_imp_w4 :
    ∀ l : Fin 64,
      orMaskList (fun r x => x.getLsbD l.val ^^ decide (16 ≤ r ∧ r < 48)) (fun _ x => ~~~x)
        0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

lemma obsTable_mask_and_B0 :
    ∀ i : Fin 64,
      orMaskList (fun r x => decide (r < 32) && x.getLsbD i.val) (fun _ x => x)
        0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

/-- Rows `0..15` together set every output bit. -/
lemma obsTable_mask_B0_16 :
    orMaskList (fun r _ => decide (r < 16)) (fun _ x => x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

/-- Complements of rows `32..47` together set every output bit. -/
lemma obsTable_mask_not_B1_16 :
    orMaskList (fun r _ => decide (32 ≤ r ∧ r < 48)) (fun _ x => ~~~x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

/-- Complements of rows `16..31` together set every output bit. -/
lemma obsTable_mask_not_B0_hi16 :
    orMaskList (fun r _ => decide (16 ≤ r ∧ r < 32)) (fun _ x => ~~~x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

/--
On rows `0..31`, bit 4 of `seed64` is false below 16 and true from 16 onward,
so OR-ing the row or its complement witnesses every output bit disagreeing
with bit 4.
-/
lemma obsTable_mask_ne_w4_B0 :
    orMaskList (fun r _ => decide (r < 32))
      (fun r x => if 16 ≤ r then ~~~x else x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

lemma obsTable_not_zero_B0_16 :
    ∀ i : Fin 64, ∃ r : Fin 64, r.val < 16 ∧ (obsTable[r]).getLsbD i.val = true := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_B0_16 i
  exact ⟨r, of_decide_eq_true hp, hf⟩

lemma obsTable_not_one_B1_16 :
    ∀ i : Fin 64, ∃ r : Fin 64, 32 ≤ r.val ∧ r.val < 48 ∧
      (obsTable[r]).getLsbD i.val = false := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_not_B1_16 i
  simp only [decide_eq_true_eq] at hp
  rw [BitVec.getLsbD_not] at hf
  exact ⟨r, hp.1, hp.2, by simpa [i.isLt] using hf⟩

lemma obsTable_not_one_B0_hi16 :
    ∀ i : Fin 64, ∃ r : Fin 64, 16 ≤ r.val ∧ r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = false := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_not_B0_hi16 i
  simp only [decide_eq_true_eq] at hp
  rw [BitVec.getLsbD_not] at hf
  exact ⟨r, hp.1, hp.2, by simpa [i.isLt] using hf⟩

lemma obsTable_ne_w4_B0 :
    ∀ i : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val ≠ (seed64 r).getLsbD 4 := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_ne_w4_B0 i
  have hr : r.val < 32 := of_decide_eq_true hp
  refine ⟨r, hr, ?_⟩
  rw [seed64_getLsbD_4 r]
  by_cases h16 : 16 ≤ r.val
  · simp only [h16, ↓reduceIte, BitVec.getLsbD_not, i.isLt, decide_true] at hf
    simp [h16, show r.val < 48 by omega]
    simpa using hf
  · simp only [h16, ↓reduceIte] at hf
    simp [h16]
    exact hf

lemma obsTable_pair_not_imp_hi :
    ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
        (obsTable[r]).getLsbD i.val = false := by
  intro l i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ (obsTable_mask_not_imp_hi l) i
  refine ⟨r, hp, ?_⟩
  rw [BitVec.getLsbD_not] at hf
  simpa [i.isLt] using hf

lemma obsTable_pair_not_imp_w4 :
    ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
        (obsTable[r]).getLsbD i.val = false := by
  intro l i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ (obsTable_mask_not_imp_w4 l) i
  refine ⟨r, ?_, ?_⟩
  · rwa [seed64_getLsbD_4 r]
  · rw [BitVec.getLsbD_not] at hf
    simpa [i.isLt] using hf

lemma obsTable_pair_and_not_zero_B0 :
    ∀ i j : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = true ∧ (obsTable[r]).getLsbD j.val = true := by
  intro i j
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ (obsTable_mask_and_B0 i) j
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨r, hp.1, hp.2, hf⟩


/-! ## Partial GF(2) inner products, for the row-combination swap

`gf2InnerProduct` is the full 64-bit product. The swap below peels one table
row at a time, so it needs the same linearity on a prefix of length `k`.
-/
lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by
  decide

lemma obs_gf2Dot_ite_right (m a : u64) (b : Bool) :
    gf2InnerProduct m (if b then a else 0#64) = (b && gf2InnerProduct m a) := by
  cases b
  · simp [gf2Dot_zero_right]
  · simp

/-! ## Dual-basis certificate -/

lemma obsDual_rowComb :
    ∀ j : Fin 64, obsRowComb dualRows[j] 64 =
      obsDualPiv j ^^^ (if u62Cert.getLsbD j.val then BitVec.twoPow 64 62 else 0#64) := by
  decide +kernel

lemma obsDual_allOnes :
    ∀ j : Fin 64, gf2InnerProduct dualRows[j] (BitVec.allOnes 64) = decide (j.val = 63) := by
  decide +kernel

lemma obsDual_vHi :
    ∀ j : Fin 64, gf2InnerProduct dualRows[j] obsVHi = u65Cert.getLsbD j.val := by
  decide +kernel

lemma obsDualPiv_62 : obsDualPiv 62 = BitVec.twoPow 64 63 := by decide

lemma obsDualPiv_63 : obsDualPiv 63 = 0#64 := by decide

/-- A 7-element subset is already enough to show that a finite set has size at least 7. -/
lemma seven_le_card_of_subset {s t : Finset (Fin 64)} (hsub : t ⊆ s) (hcard : t.card = 7) :
    7 ≤ s.card :=
  hcard ▸ Finset.card_le_card hsub

lemma u65Cert_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ u65Cert.getLsbD t.val = true)).card := by
  refine seven_le_card_of_subset (t :=
      ({(2 : Fin 64), 3, 4, 5, 8, 9, 10} : Finset (Fin 64))) ?_ (by decide)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma u62Cert_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ u62Cert.getLsbD t.val = true)).card := by
  refine seven_le_card_of_subset (t :=
      ({(1 : Fin 64), 3, 7, 9, 10, 15, 16} : Finset (Fin 64))) ?_ (by decide)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma u62_xor_u65_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 =>
      t.val < 62 ∧ (u62Cert ^^^ u65Cert).getLsbD t.val = true)).card := by
  refine seven_le_card_of_subset (t :=
      ({(1 : Fin 64), 2, 4, 5, 7, 8, 11} : Finset (Fin 64))) ?_ (by decide)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Adding one selected row keeps the combined equation zero, because the new
term is `D · (E ⊕ c1 ⊕ chi · h) = D · 0`. -/
lemma obsLin_swap_step (A B C D E c1 chi h : Bool)
    (ih : (A ^^ (c1 && B) ^^ (chi && C)) = false)
    (hrow : (E ^^ c1 ^^ (chi && h)) = false) :
    ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
  revert A B C D E c1 chi h
  decide

/-- XOR-ing the 64 row equations selected by `d` produces one equation on the
combined observation, the combined constant, and the combined `v_hi` bit. -/
lemma obsLin_swap (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (d : u64) (k : ℕ) (hk : k ≤ 64) :
    (gf2InnerProduct mask (obsRowComb d k) ^^ (c1 && gf2DotAux k d (BitVec.allOnes 64)) ^^
      (chi && gf2DotAux k d obsVHi)) = false := by
  induction k with
  | zero => simp [obsRowComb, gf2DotAux, gf2Dot_zero_right]
  | succ k ih =>
    have hk' : k < 64 := by omega
    have e1 : obsRowComb d (k + 1) =
        obsRowComb d k ^^^ (if d.getLsbD k then obsTable[k] else 0#64) := by
      simp only [obsRowComb, hk', ↓reduceDIte]
    have e2 : gf2DotAux (k + 1) d (BitVec.allOnes 64) =
        (gf2DotAux k d (BitVec.allOnes 64) ^^ (d.getLsbD k && true)) := by
      show (gf2DotAux k d (BitVec.allOnes 64) ^^
          (d.getLsbD k && (BitVec.allOnes 64).getLsbD k)) = _
      rw [BitVec.getLsbD_allOnes]
      simp [hk']
    have e3 : gf2DotAux (k + 1) d obsVHi =
        (gf2DotAux k d obsVHi ^^ (d.getLsbD k && decide (32 ≤ k))) := by
      show (gf2DotAux k d obsVHi ^^ (d.getLsbD k && obsVHi.getLsbD k)) = _
      rw [obsVHi_getLsbD ⟨k, hk'⟩]
    rw [e1, e2, e3, gf2Dot_xor_right, obs_gf2Dot_ite_right]
    exact obsLin_swap_step _ _ _ _ _ _ _ _ (ih (by omega)) (hrow ⟨k, hk'⟩)

/-- Dual-basis readout: coordinate `j` of any linear dependence is determined by
the two free bits `mask[62]` and `chi`. -/
lemma obsLin_key (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (j : Fin 64) :
    ((gf2InnerProduct mask (obsDualPiv j) ^^ (u62Cert.getLsbD j.val && mask.getLsbD 62)) ^^
      (c1 && decide (j.val = 63)) ^^ (chi && u65Cert.getLsbD j.val)) = false := by
  have hs := obsLin_swap mask c1 chi hrow dualRows[j] 64 le_rfl
  have hC2 : gf2DotAux 64 dualRows[j] (BitVec.allOnes 64) = decide (j.val = 63) :=
    obsDual_allOnes j
  have hC3 : gf2DotAux 64 dualRows[j] obsVHi = u65Cert.getLsbD j.val :=
    obsDual_vHi j
  rw [obsDual_rowComb j, hC2, hC3, gf2Dot_xor_right, obs_gf2Dot_ite_right,
    gf2Dot_unit_right mask ⟨62, by omega⟩] at hs
  simpa using hs

lemma obsLin_mask_lo (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (t : Fin 64) (ht : t.val < 62) :
    mask.getLsbD t.val =
      ((u62Cert.getLsbD t.val && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD t.val)) := by
  have hk := obsLin_key mask c1 chi hrow t
  simp only [obsDualPiv, ht, ↓reduceIte, gf2Dot_unit_right mask t,
    show t.val ≠ 63 by omega, decide_false, Bool.and_false, Bool.xor_false] at hk
  generalize mask.getLsbD t.val = x at hk ⊢
  generalize (u62Cert.getLsbD t.val && mask.getLsbD 62) = y at hk ⊢
  generalize (chi && u65Cert.getLsbD t.val) = z at hk ⊢
  revert x y z
  decide

lemma obsLin_mask_63 (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    mask.getLsbD 63 =
      ((u62Cert.getLsbD 62 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 62)) := by
  have hk := obsLin_key mask c1 chi hrow 62
  rw [obsDualPiv_62, gf2Dot_unit_right mask ⟨63, by omega⟩] at hk
  revert hk
  generalize mask.getLsbD 63 = x
  generalize mask.getLsbD 62 = y
  cases chi <;> cases c1 <;> cases x <;> cases y <;> decide

lemma obsLin_c1 (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    c1 = ((u62Cert.getLsbD 63 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 63)) := by
  have hk := obsLin_key mask c1 chi hrow 63
  rw [obsDualPiv_63, gf2Dot_zero_right] at hk
  revert hk
  generalize mask.getLsbD 62 = y
  cases chi <;> cases c1 <;> cases y <;> decide

/-- If `mask` agrees with a vector of weight at least 7 on bits `0..61`, then
`mask` itself has weight at least 7. -/
lemma obsLin_weight_of_lo62 (mask V : u64)
    (hV : 7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ V.getLsbD t.val = true)).card)
    (hm : ∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val = V.getLsbD t.val) :
    7 ≤ (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card := by
  refine le_trans hV (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  rw [hm t ht.1]
  exact ht.2

/-- No nonzero combination of at most 6 of the 66 columns
`obs_0, …, obs_63, 1, v_hi` vanishes on the 64 test seeds. The three nonzero
nullspace weights are 29, 37, and 36. -/
lemma obsTable_lin_indep (mask : u64) (c1 chi : Bool)
    (hcard :
      (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
        c1.toNat + chi.toNat ≤ 6)
    (h : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    mask = 0 ∧ c1 = false ∧ chi = false := by
  have hlow := obsLin_mask_lo mask c1 chi h
  have h63 := obsLin_mask_63 mask c1 chi h
  have hc1 := obsLin_c1 mask c1 chi h
  cases h62 : mask.getLsbD 62 <;> cases chi
  · refine ⟨?_, ?_, rfl⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [show (0 : u64) = 0#64 from rfl, BitVec.getLsbD_zero]
      by_cases hi62 : i < 62
      · rw [hlow ⟨i, hi⟩ hi62, h62]
        simp
      · rcases (show i = 62 ∨ i = 63 by omega) with rfl | rfl
        · exact h62
        · rw [h63, h62]
          simp
    · rw [hc1, h62]
      simp
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask u65Cert u65Cert_weight_lo62 (fun t ht => by
      rw [hlow t ht, h62]; simp)
    simp only [Bool.toNat_true] at hcard
    omega
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask u62Cert u62Cert_weight_lo62 (fun t ht => by
      rw [hlow t ht, h62]; simp)
    simp only [Bool.toNat_false] at hcard
    omega
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask (u62Cert ^^^ u65Cert) u62_xor_u65_weight_lo62
      (fun t ht => by
        rw [hlow t ht, h62, BitVec.getLsbD_xor]; simp)
    simp only [Bool.toNat_true] at hcard
    omega

/-! ## Assembly -/

/--
The 64 test seeds give the empirical observation properties: the low bits match
the seed, the dual rows certify linear independence of weight at most 6, and
each remaining table fact is an `orMaskList` all-ones check transported along
`obsTable_eq`.
-/
lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decorationObs_low_lt4
  · exact decorationObs_low_eq4
  · intro mask c1 chi hcard h
    refine obsTable_lin_indep mask c1 chi hcard ?_
    intro r
    have := h r
    rw [obsTable_eq r] at this
    exact this
  · intro i
    obtain ⟨r, hr, hb⟩ := obsTable_not_zero_B0_16 i
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val = true
    rw [seed64_of_lt32 r (by omega), obsTable_eq]
    exact hb
  · intro i
    obtain ⟨r, h1, h2, hb⟩ := obsTable_not_one_B1_16 i
    refine ⟨⟨r.val - 32, by omega⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32))).getLsbD i.val
      = false
    rw [seed64_of_ge32 r h1, obsTable_eq]
    exact hb
  · intro i
    obtain ⟨r, h1, h2, hb⟩ := obsTable_not_one_B0_hi16 i
    refine ⟨⟨r.val - 16, by omega⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 (16 + (r.val - 16)))).getLsbD i.val = false
    rw [show 16 + (r.val - 16) = r.val by omega, seed64_of_lt32 r h2, obsTable_eq]
    exact hb
  · intro i
    obtain ⟨r, hr, hb⟩ := obsTable_ne_w4_B0 i
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val ≠
      (BitVec.ofNat 64 r.val).getLsbD 4
    rw [seed64_of_lt32 r hr, obsTable_eq]
    exact hb
  · intro l i
    simp only [obsTable_eq]
    exact obsTable_pair_not_imp_hi l i
  · intro l i
    simp only [obsTable_eq]
    exact obsTable_pair_not_imp_w4 l i
  · intro i j
    obtain ⟨r, hr, h1, h2⟩ := obsTable_pair_and_not_zero_B0 i j
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
      (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD j.val = true
    rw [seed64_of_lt32 r hr, obsTable_eq]
    exact ⟨h1, h2⟩

/-- Guess-digit inputs ignore the observation word. -/
lemma inputWires_guess_indep_obs (rs : List ℕ) (o o' : u64) (g : Fin rs.prod)
    (i : Fin (64 + digitWidth rs)) (hi : 64 ≤ i.val) :
    inputWires rs o g i = inputWires rs o' g i := by
  have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth rs)) := by
    apply Fin.ext
    simp [Fin.natAdd]
    omega
  rw [hi', inputWires_natAdd, inputWires_natAdd]

/-- Observation inputs ignore the guess. -/
lemma inputWires_obs_indep_guess (rs : List ℕ) (o : u64) (g g' : Fin rs.prod)
    (i : Fin (64 + digitWidth rs)) (hi : i.val < 64) :
    inputWires rs o g i = inputWires rs o g' i := by
  have hi' : i = Fin.castAdd (digitWidth rs) (⟨i.val, hi⟩ : Fin 64) := Fin.ext rfl
  rw [hi', inputWires_castAdd, inputWires_castAdd]

/-- Every input index is either an observation bit or a guess digit. -/
lemma inputIndex_obs_or_guess {D : ℕ} (ι : Fin (64 + D)) :
    (∃ i : Fin 64, ι = Fin.castAdd D i) ∨
      ∃ j : Fin D, ι = Fin.natAdd 64 j := by
  by_cases h : ι.val < 64
  · exact Or.inl ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
  · exact Or.inr ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp; omega)⟩

/-- An observation wire of `inputWires` is the corresponding observation bit. -/
lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := by
  rw [inputWires_castAdd]
  rfl

/-- A guess wire of `inputWires` is the corresponding mixed-radix digit. -/
lemma inputWires_guess_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod)
    (j : Fin (digitWidth rs)) :
    inputWires rs o g (Fin.natAdd 64 j) = digitBits rs g j :=
  inputWires_natAdd rs o g j

/--
If `g w` is an inverting guess for `w`, the circuit copies each bit of `w`
onto the corresponding output wire.
-/
lemma invert_output_bit (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (g : u64 → Fin rs.prod)
    (hg : ∀ w : u64,
      BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (g w))) = w)
    (w : u64) (k : Fin 64) :
    c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) =
      w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hg w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

/--
If a wire uses no observation input, its trace is independent of the observation
word: `Program.trace_congr` applies because every supporting input is a guess wire.
-/
lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : ¬ wireUsesObs c v)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := by
  apply Program.trace_congr
  intro i hi
  apply inputWires_guess_indep_obs
  by_contra hlt
  exact hnobs ⟨i, hi, by omega⟩

/--
If a wire uses no guess input, its trace is independent of the guess: every
supporting input is an observation wire.
-/
lemma trace_indep_guess (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hng : ¬ wireUsesGuess c v)
    (o : u64) (g g' : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o g') v := by
  apply Program.trace_congr
  intro i hi
  apply inputWires_obs_indep_guess
  by_contra hge
  exact hng ⟨i, hi, by omega⟩

/-- A wire with empty support evaluates to a constant, independent of all inputs. -/
lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size)
    (he : c.program.wireSupport v = ∅)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := by
  apply Program.trace_congr
  intro i hi
  rw [he] at hi
  exact absurd hi (Finset.notMem_empty i)

lemma wireUsesObs_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (idx : Fin (64 + D)) :
    wireUsesObs c (Wire.input idx) ↔ idx.val < 64 := by
  simp [wireUsesObs, Program.wireSupport_input]

lemma wireUsesGuess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (idx : Fin (64 + D)) :
    wireUsesGuess c (Wire.input idx) ↔ 64 ≤ idx.val := by
  simp [wireUsesGuess, Program.wireSupport_input]

/-- A mixed output cannot be an input wire, so it is a mixed gate. -/
lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r := by
  intro k hk
  have hmem := (Finset.mem_filter.mp hk).2
  cases hok : c.outputs k with
  | input idx =>
    rw [hok, wireUsesObs_input, wireUsesGuess_input] at hmem
    omega
  | gate r =>
    rw [hok] at hmem
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩

/-- A guess-only output is a guess input wire or a guess-only gate. -/
lemma S_guess_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
      ∃ r ∈ G_guess c, c.outputs k = .gate r := by
  intro k hk
  have hmem := (Finset.mem_filter.mp hk).2
  cases hok : c.outputs k with
  | input idx =>
    rw [hok, wireUsesObs_input, wireUsesGuess_input] at hmem
    left
    refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
    congr 1
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega
  | gate r =>
    rw [hok] at hmem
    exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩

/-- An obs-only output is an observation input wire or an obs-only gate. -/
lemma S_obs_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
      ∃ r ∈ G_obs c, c.outputs k = .gate r := by
  intro k hk
  have hmem := (Finset.mem_filter.mp hk).2
  cases hok : c.outputs k with
  | input idx =>
    rw [hok, wireUsesObs_input, wireUsesGuess_input] at hmem
    left
    exact ⟨⟨idx.val, by omega⟩, rfl⟩
  | gate r =>
    rw [hok] at hmem
    exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩

/-- The four gate classes partition the gates. -/
lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c.size)))
    (fun r => wireUsesObs c (Wire.gate r))
  have e2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin c.size)).filter
      (fun r => wireUsesObs c (Wire.gate r)))
    (fun r => wireUsesGuess c (Wire.gate r))
  have e3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin c.size)).filter
      (fun r => ¬wireUsesObs c (Wire.gate r)))
    (fun r => wireUsesGuess c (Wire.gate r))
  simp only [Finset.filter_filter] at e2 e3
  rw [Finset.card_univ, Fintype.card_fin] at e1
  unfold G_const G_obs G_guess G_mix
  omega

/--
If every output has nonempty support, the three output classes partition the
64 output bits: a nonempty support uses an observation input, a guess input, or both.
-/
lemma output_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 := by
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 64)))
    (fun k => wireUsesObs c (c.outputs k))
  have e2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 64)).filter (fun k => wireUsesObs c (c.outputs k)))
    (fun k => wireUsesGuess c (c.outputs k))
  have e3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 64)).filter (fun k => ¬wireUsesObs c (c.outputs k)))
    (fun k => wireUsesGuess c (c.outputs k))
  simp only [Finset.filter_filter] at e2 e3
  have hempty : (Finset.univ : Finset (Fin 64)).filter
      (fun k => ¬wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _ ⟨hno, hng⟩
    obtain ⟨i, hi⟩ := hne k
    by_cases hlt : i.val < 64
    · exact hno ⟨i, hi, hlt⟩
    · exact hng ⟨i, hi, by omega⟩
  rw [hempty, Finset.card_empty] at e3
  rw [Finset.card_univ, Fintype.card_fin] at e1
  unfold S_obs S_guess S_mix
  omega

/--
If outputs are injective, mixed outputs plus unused mixed gates cannot exceed
the number of mixed gates.
-/
lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ G_mix c) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (S_mix c).card + R.card ≤ (G_mix c).card := by
  classical
  have hmaps : Set.MapsTo c.outputs (S_mix c : Set (Fin 64))
      (↑(((G_mix c) \ R).image (Wire.gate (inputCount := 64 + D))) :
        Set (Wire (64 + D) c.size)) := by
    intro k hk
    obtain ⟨r, hr, hkr⟩ := S_mix_output_is_gate c k hk
    have hrR : r ∉ R := fun hrR => hRout r hrR k hkr
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨r, Finset.mem_sdiff.mpr ⟨hr, hrR⟩, hkr.symm⟩
  have hle := Finset.card_le_card_of_injOn c.outputs hmaps (fun a _ b _ h => hinj h)
  rw [Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h),
    Finset.card_sdiff_of_subset hR] at hle
  have hRle := Finset.card_le_card hR
  omega

/-- Injective outputs send mixed bits onto mixed gates, so `|S_mix| ≤ |G_mix|`. -/
lemma S_mix_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (S_mix c).card ≤ (G_mix c).card := by
  have h0 := S_mix_card_add_unused_le c hinj ∅ (Finset.empty_subset _) (by simp)
  simpa using h0

/--
If no gate is guess-only, every guess-only output is a guess input wire.
-/
lemma S_guess_is_guess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hG : G_guess c = ∅) :
    ∀ k ∈ S_guess c, ∃ j : Fin D,
      c.outputs k = Wire.input (Fin.natAdd 64 j) := by
  intro k hk
  rcases S_guess_output_shape c k hk with h | ⟨r, hr, _⟩
  · exact h
  · rw [hG] at hr
    exact (Finset.notMem_empty r hr).elim

/--
If outputs are injective, `|S_guess| = D`, and no gate is guess-only, then every
guess input appears as some guess-only output.
-/
lemma S_guess_covers_guess_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hG : (G_guess c).card = 0)
    (hcard : (S_guess c).card = D) :
    ∀ j : Fin D, ∃ m ∈ S_guess c,
      c.outputs m = Wire.input (Fin.natAdd 64 j) := by
  classical
  have hSin := S_guess_is_guess_input c (Finset.card_eq_zero.mp hG)
  intro j
  obtain ⟨m, hm, hj⟩ := Finset.surj_on_of_inj_on_of_card_le
    (s := S_guess c) (t := (Finset.univ : Finset (Fin D)))
    (fun k hk => (hSin k hk).choose) (fun _ _ => Finset.mem_univ _)
    (fun k₁ k₂ hk₁ hk₂ heq => hinj (by
      rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq]))
    (by rw [Finset.card_univ, Fintype.card_fin, hcard]) j (Finset.mem_univ j)
  exact ⟨m, hm, by rw [hj]; exact (hSin m hm).choose_spec⟩

/--
An inverting circuit has injective, non-constant outputs, and the guess-only
outputs are a surjective image of the guess space, so `2 ^ |S_guess| ≤ rs.prod`.
The last two facts use `trace_const_of_empty_support` and `trace_indep_obs`.
-/
theorem circuitInverts_basic (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod := by
  have hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
      c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val := by
    intro w
    obtain ⟨g, hg⟩ := hinv w
    refine ⟨g, fun k => ?_⟩
    have hbit := congrArg (fun v : u64 => v[k.val]) hg
    simpa [BitVec.getElem_ofFnLE] using hbit
  have hev : ∀ (x : Fin (64 + digitWidth rs) → Bool) (k : Fin 64),
      c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ heq
    obtain ⟨g, hg⟩ := hout (BitVec.twoPow 64 k₁.val)
    have h1 := hg k₁
    have h2 := hg k₂
    rw [hev, heq, ← hev, h2] at h1
    simp at h1
    exact Fin.ext h1.symm
  · intro k
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨g₀, h₀⟩ := hout 0#64
    obtain ⟨g₁, h₁⟩ := hout (BitVec.allOnes 64)
    have htr := trace_const_of_empty_support c (c.outputs k) hne
      (inputWires rs (obs 0#64) g₀) (inputWires rs (obs (BitVec.allOnes 64)) g₁)
    have e0 := h₀ k
    have e1 := h₁ k
    rw [hev] at e0 e1
    rw [htr, e1] at e0
    rw [BitVec.getLsbD_allOnes, BitVec.getLsbD_zero] at e0
    simp [k.isLt] at e0
  · set S := S_guess c with hS
    have hstar : ∀ (w : u64) (g : Fin rs.prod) (k : Fin 64), k ∈ S →
        c.eval gf2Interp (inputWires rs (obs w) g) k =
          c.eval gf2Interp (inputWires rs 0#64 g) k := by
      intro w g k hk
      have hnobs := (Finset.mem_filter.mp hk).2.1
      rw [hev, hev]
      exact trace_indep_obs rs c (c.outputs k) hnobs (obs w) 0#64 g
    let Ψ : Fin rs.prod → (S → Bool) := fun g k =>
      c.eval gf2Interp (inputWires rs 0#64 g) k.val
    have hsurj : Function.Surjective Ψ := by
      intro f
      let w : u64 := BitVec.ofFnLE fun k : Fin 64 => if h : k ∈ S then f ⟨k, h⟩ else false
      obtain ⟨g, hg⟩ := hout w
      refine ⟨g, funext fun ⟨k, hk⟩ => ?_⟩
      show c.eval gf2Interp (inputWires rs 0#64 g) k = f ⟨k, hk⟩
      rw [← hstar w g k hk, hg k]
      simp [w, k.isLt, hk]
    have hcard := Fintype.card_le_of_surjective Ψ hsurj
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] using hcard

theorem obsInput_output_lt_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (i : Fin (64 + digitWidth rs))
    (hk : c.outputs k = Wire.input i) (hi : i.val < 64) : k.val < 4 :=
by
  by_contra hlt4
  have h : 4 ≤ k.val := Nat.le_of_not_lt hlt4
  obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 ⟨i.val, hi⟩
  obtain ⟨g, hg⟩ := hinv (BitVec.ofNat 64 r.val)
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) hg
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  have hi_eq : i = Fin.castAdd (digitWidth rs) ⟨i.val, hi⟩ := Fin.ext rfl
  have hin := inputWires_castAdd rs (obs (BitVec.ofNat 64 r.val)) g ⟨i.val, hi⟩
  rw [← hi_eq] at hin
  simp only [Circuit.eval, Function.comp_apply, hk,
    Program.trace_input, hin] at hbit
  rw [ofNat_getLsbD_false_of_lt_two_pow (e := 4)
      (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) h] at hbit
  have hr' : (RawBits.toBits (obs (BitVec.ofNat 64 r.val))).getLsbD i.val = true := hr
  rw [hr'] at hbit
  exact absurd hbit (by decide)

/--
If outputs are injective and every wire of `S` is a gate from `G`, then
`|S| ≤ |G|`.
-/
lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := by
  have hsub : S.image c.outputs ⊆ G.image Wire.gate := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, hout⟩ := hSG k hk
    exact Finset.mem_image.mpr ⟨r, hr, hout.symm⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h)] at hcard

/--
A high obs-only output cannot be an observation input, because those only
produce bits `< 4`. It is therefore an obs-only gate.
-/
lemma high_obs_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Wire.input i →
      i.val < 64 → k.val < 4) :
    ∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  rcases S_obs_output_shape c k hkS with ⟨i, hi⟩ | hgate
  · exfalso
    have hlt := hlow k (Fin.castAdd D i) hi (by simp)
    omega
  · exact hgate

/-- High obs-only outputs inject into obs-only gates. -/
lemma high_obs_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Wire.input i →
      i.val < 64 → k.val < 4) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card :=
  card_le_of_outputs_are_gates c hinj _ _ (high_obs_output_is_gate c hlow)

/-- At most four obs-only outputs can sit in bits `< 4`. -/
lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S_obs c)
    (fun k : Fin 64 => 4 ≤ k.val)
  have hsub : (S_obs c).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆
      Finset.univ.filter (fun k : Fin 64 => k.val < 4) := by
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
  have hlow4 : (Finset.univ.filter (fun k : Fin 64 => k.val < 4)).card = 4 := by
    rw [Fin.card_filter_val_lt]; rfl
  have := Finset.card_le_card hsub
  omega

/--
A gate may only read earlier gates: each line of a `Program` is topologically
ordered, so a wire `gate j` appearing in line `r` satisfies `j < r`.
-/
lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g)
    (h : (p.lines r).wires a = Wire.gate j) : j < r := by
  suffices ∀ {g : ℕ} (p : Program gf2Sig n g)
      (r : Fin g) a (j : Fin g), (p.lines r).wires a = Wire.gate j → j < r from
    this p r a j h
  intro g p
  induction p with
  | empty => intro r; exact r.elim0
  | @gate g q line ih =>
    intro r
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = line.mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < Fin.last g := by
        intro l hl
        subst hl
        intro a j h
        change Wire.Renaming.castSucc.apply (line.wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : line.wires a with
        | input i => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h
          simp [Wire.castSucc] at h
          subst h
          exact Fin.castSucc_lt_last j'
      exact key _ (Program.lines_gate_last q line)
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = (q.lines r').mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < r'.castSucc := by
        intro l hl
        subst hl
        intro a j h
        change Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : (q.lines r').wires a with
        | input i => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h
          simp [Wire.castSucc] at h
          subst h
          exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
      exact key _ (Program.lines_gate_castSucc q line r')

/--
A GF(2) gate is either a constant with empty support, or an `xor`/`and` of two
earlier wires.
-/
theorem gf2_gate_cases {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Wire n g),
      (∀ k : Fin g, v = Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) =
        (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
         else (p.trace gf2Interp x v && p.trace gf2Interp x v')) :=
by
  have hs : p.wireSupport (Wire.gate r) =
      Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) := by
    show p.eval _ _ r = _
    rw [← Program.lines_eval]
    rfl

  have hv : ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) =
      gf2Interp (p.lines r).op (fun a => p.trace gf2Interp x ((p.lines r).wires a)) := by
    intro x
    show p.eval _ _ r = _
    rw [← Program.lines_eval]
    rfl
  have ho : ∀ a (k : Fin g), (p.lines r).wires a = Wire.gate k →
      k.val < r.val := fun a k h => program_wire_gate_lt p r a k h

  generalize p.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  cases op with
  | const b =>
    left
    refine ⟨?_, b, fun x => (hv x).trans rfl⟩
    rw [hs]
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨a, _⟩
    exact Fin.elim0 a
  | xor =>
    right
    refine ⟨true, ws 0, ws 1, ho 0, ho 1, ?_, fun x => (hv x).trans rfl⟩
    rw [hs]
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨a, ha⟩
      match a, ha with
      | ⟨0, _⟩, ha => exact Or.inl ha
      | ⟨1, _⟩, ha => exact Or.inr ha
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  | and =>
    right
    refine ⟨false, ws 0, ws 1, ho 0, ho 1, ?_, fun x => (hv x).trans rfl⟩
    rw [hs]
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨a, ha⟩
      match a, ha with
      | ⟨0, _⟩, ha => exact Or.inl ha
      | ⟨1, _⟩, ha => exact Or.inr ha
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩

/-- `xor` and `and` do not depend on the order of their arguments. -/
lemma bool_bin_comm (isXor : Bool) (x y : Bool) :
    (if isXor then (x ^^ y) else (x && y)) =
      (if isXor then (y ^^ x) else (y && x)) := by
  cases isXor <;> simp [Bool.xor_comm, Bool.and_comm]

/--
An observation bit AND an arbitrary function cannot equal a seed bit `≥ 4`:
some `B1[:16]` seed clears the observation bit while the high seed bit stays set.
-/
theorem obs_and_ne_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val :=
by
  intro i x hx Y h

  obtain ⟨r, hr⟩ := hobs.not_one_B1_16 i
  have hw : (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD x.val = true :=
    allOnes_xor_ofNat_getLsbD_true x.isLt
      (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) hx

  have hspec := h (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
  rw [hr, hw, Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

/--
An observation bit is neither a high seed bit nor the XOR of two distinct high
seed bits: some `B0[:16]` seed sets the observation bit while those seed bits
are clear.
-/
theorem obs_ne_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    (∀ (i p : Fin 64), 4 ≤ p.val →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val) ∧
    (∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val)) :=
by

  refine ⟨?_, ?_⟩
  · intro i p hp h
    obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
    have h1 := h (BitVec.ofNat 64 r.val)
    rw [hr, ofNat_getLsbD_false_of_lt_two_pow
      (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) hp] at h1
    exact Bool.noConfusion h1
  · intro i p q hp hq _hpq h
    obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
    have h2 := h (BitVec.ofNat 64 r.val)
    rw [hr, ofNat_getLsbD_false_of_lt_two_pow
        (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) hp,
      ofNat_getLsbD_false_of_lt_two_pow
        (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) hq] at h2
    exact Bool.noConfusion h2

/--
The XOR of two observation bits cannot equal the XOR of two distinct high seed
bits. Equal observation bits cancel, and a mixed pair has weight at most 3
against a linear form of weight 7.
-/
theorem obs_pair_ne_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val) :=
by
  intro i₀ i₁ a b ha hb hab h
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab

  by_cases hi : i₀ = i₁
  · subst hi
    have := h (BitVec.twoPow 64 a.val)
    simp at this
    exact hab' this.symm
  have hi' : i₀.val ≠ i₁.val := Fin.val_ne_of_ne hi

  have key : ∀ p q : Fin 64, p.val = 4 → 5 ≤ q.val →
      (∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD p.val ^^ w.getLsbD q.val)) → False := by
    intro p q hp4 hq5 hpq
    have hweight : (Finset.univ.filter (fun i : Fin 64 =>
        (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 4).getLsbD i.val
          = true)).card ≤ 3 := by
      calc _ ≤ ({i₀, i₁, ⟨4, by decide⟩} : Finset (Fin 64)).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor,
              BitVec.getLsbD_twoPow] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne
            push Not at hne
            have h0 : i₀.val ≠ i.val := fun e => hne.1 (Fin.ext e.symm)
            have h1 : i₁.val ≠ i.val := fun e => hne.2.1 (Fin.ext e.symm)
            have h4 : (4 : ℕ) ≠ i.val := fun e => hne.2.2 (Fin.ext e.symm)
            simp [h0, h1, h4] at hi
        _ ≤ 3 := Finset.card_le_three
    have hrel : ∀ r : Fin 64,
        (gf2InnerProduct (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
            BitVec.twoPow 64 4) (obs (seed64 r)) ^^ true ^^
          (true && decide (32 ≤ r.val))) = false := by
      intro r
      have e1 := hpq (seed64 r)
      rw [hp4, seed64_getLsbD_hi r q.val hq5 q.isLt] at e1
      have e2 := hobs.low_eq4 (seed64 r)
      rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_unit _ i₀, gf2Dot_unit _ i₁,
        gf2Dot_unit _ ⟨4, by decide⟩, e1, e2]
      generalize (seed64 r).getLsbD 4 = A
      generalize decide (32 ≤ r.val) = B
      revert A B
      decide
    have := (hobs.lin_indep _ true true (by simp only [Bool.toNat_true]; omega) hrel).2.1
    exact absurd this (by decide)
  by_cases ha4 : a.val = 4
  · exact key a b ha4 (by omega) h
  by_cases hb4 : b.val = 4
  · exact key b a hb4 (by omega) (fun w => by rw [h w, Bool.xor_comm])

  have hweight : (Finset.univ.filter (fun i : Fin 64 =>
      (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val).getLsbD i.val = true)).card ≤ 2 := by
    calc _ ≤ ({i₀, i₁} : Finset (Fin 64)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor,
            BitVec.getLsbD_twoPow] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hne
          push Not at hne
          have h0 : i₀.val ≠ i.val := fun e => hne.1 (Fin.ext e.symm)
          have h1 : i₁.val ≠ i.val := fun e => hne.2 (Fin.ext e.symm)
          simp [h0, h1] at hi
      _ ≤ 2 := Finset.card_le_two
  have hrel : ∀ r : Fin 64,
      (gf2InnerProduct (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) (obs (seed64 r)) ^^
        false ^^ (false && decide (32 ≤ r.val))) = false := by
    intro r
    rw [gf2Dot_xor, gf2Dot_unit _ i₀, gf2Dot_unit _ i₁, h,
      seed64_getLsbD_hi r a.val (by omega) a.isLt, seed64_getLsbD_hi r b.val (by omega) b.isLt]
    simp
  have hmask := (hobs.lin_indep _ false false (by simp only [Bool.toNat_false]; omega) hrel).1
  have := congrArg (fun x : u64 => x.getLsbD i₀.val) hmask
  simp at this
  exact hi' this


/--
An obs-affine form of length at most 4 equals a high bit `w_k` (`k ≥ 4`) only for
bit 4 with constant term `true` (`o_4 ⊕ 1`). For `k ≥ 5` the form plus `v_hi` is a
low-weight GF(2) relation; for `k = 4` the same holds after adding `o_4`.
-/
lemma obs_affine_ne_bit (obs : u64 → u64) (hobs : DecObsProps obs)
    (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) :
    k.val = 4 ∧ b = true := by
  let mask : List (Fin 64) → u64 :=
    fun L => L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64
  have hmask_nil : mask [] = 0#64 := rfl
  have hmask_cons : ∀ (i : Fin 64) (L : List (Fin 64)),
      mask (i :: L) = BitVec.twoPow 64 i.val ^^^ mask L := fun _ _ => rfl
  have hM1 : ∀ (L : List (Fin 64)) (b : Bool) (v : u64),
      (gf2InnerProduct (mask L) v ^^ b) = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) b := by
    intro L b v
    induction L with
    | nil => rw [hmask_nil, gf2Dot_zero]; simp
    | cons i L ih => rw [hmask_cons, gf2Dot_xor, gf2Dot_unit, Bool.xor_assoc, ih, List.foldr_cons]
  have hM2 : ∀ L : List (Fin 64),
      (Finset.univ.filter (fun t : Fin 64 => (mask L).getLsbD t.val = true)).card ≤
        L.length := by
    intro L
    induction L with
    | nil =>
      rw [hmask_nil]
      simp
    | cons i L ih =>
      calc _ ≤ (insert i (Finset.univ.filter (fun t : Fin 64 =>
              (mask L).getLsbD t.val = true))).card := by
            apply Finset.card_le_card
            intro t ht
            rw [Finset.mem_filter, hmask_cons, BitVec.getLsbD_xor] at ht
            rw [Finset.mem_insert, Finset.mem_filter]
            by_cases hti : i = t
            · exact Or.inl hti.symm
            · right
              refine ⟨Finset.mem_univ t, ?_⟩
              have hne : i.val ≠ t.val := fun h => hti (Fin.ext h)
              have h2 : (BitVec.twoPow 64 i.val).getLsbD t.val = false := by
                rw [BitVec.getLsbD_twoPow]
                simp [hne]
              rw [h2, Bool.false_xor] at ht
              exact ht.2
        _ ≤ _ := (Finset.card_insert_le _ _).trans (by simp only [List.length_cons]; omega)
  by_cases h5 : 5 ≤ k.val
  · exfalso
    have hw := hM2 L
    have hb1 : b.toNat ≤ 1 := by cases b <;> decide
    have hli := hobs.lin_indep (mask L) b true
      (by simp only [Bool.toNat_true]; omega)
      (by
        intro s
        rw [hM1 L b (obs (seed64 s)), h (seed64 s), seed64_getLsbD_hi s k.val h5 k.isLt]
        simp)
    exact absurd hli.2.2 (by simp)
  · have hk4 : k.val = 4 := by omega
    refine ⟨hk4, ?_⟩
    let i4 : Fin 64 := ⟨4, by norm_num⟩
    have hw := hM2 (i4 :: L)
    simp only [List.length_cons] at hw
    have hb1 : (!b).toNat ≤ 1 := by cases b <;> decide
    have hli := hobs.lin_indep (mask (i4 :: L)) (!b) false
      (by simp only [Bool.toNat_false]; omega)
      (by
        intro s
        have e1 := hM1 L b (obs (seed64 s))
        rw [h (seed64 s), hk4] at e1
        rw [hmask_cons, gf2Dot_xor, gf2Dot_unit (obs (seed64 s)) i4]
        have h4 : (obs (seed64 s)).getLsbD i4.val = !((seed64 s).getLsbD 4) :=
          hobs.low_eq4 (seed64 s)
        rw [h4]
        revert e1
        generalize gf2InnerProduct (mask L) (obs (seed64 s)) = X
        generalize (seed64 s).getLsbD 4 = W
        cases X <;> cases b <;> cases W <;> simp)
    have hb := hli.2.1
    cases b <;> simp_all

/--
A guess-free gate is either a constant with empty support, or an `xor`/`and` of
two earlier wires, each of which is an observation input or an earlier
constant/obs-only gate.
-/
lemma guessFree_gate_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : ¬ wireUsesGuess c (Wire.gate r)) :
    (c.program.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Wire (64 + D) c.size),
      (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Wire.gate r) =
        (if isXor then (c.program.trace gf2Interp x v ^^ c.program.trace gf2Interp x v')
         else (c.program.trace gf2Interp x v && c.program.trace gf2Interp x v'))) ∧
      ((∃ i : Fin 64, v = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v = Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) ∧
      ((∃ i : Fin 64, v' = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v' = Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) := by
  rcases gf2_gate_cases c.program r with hconst | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
  · exact Or.inl hconst
  · refine Or.inr ⟨isXor, v, v', htr, ?_, ?_⟩
    · cases v with
      | input idx =>
        have hmem : idx ∈ c.program.wireSupport (Wire.gate r) := by
          rw [hsupp, Program.wireSupport_input]
          exact Finset.mem_union_left _ (Finset.mem_singleton_self idx)
        have hlt : idx.val < 64 := by
          by_contra hge
          exact hr ⟨idx, hmem, by omega⟩
        refine Or.inl ⟨⟨idx.val, hlt⟩, ?_⟩
        congr 1
      | gate j =>
        have hjlt : j < r := hvlt j rfl
        have hng : ¬ wireUsesGuess c (Wire.gate j) := by
          rintro ⟨t, ht, hge⟩
          exact hr ⟨t, by rw [hsupp]; exact Finset.mem_union_left _ ht, hge⟩
        by_cases ho : wireUsesObs c (Wire.gate j)
        · exact Or.inr ⟨j, rfl, hjlt, Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hng⟩)⟩
        · exact Or.inr ⟨j, rfl, hjlt, Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hng⟩)⟩
    · cases v' with
      | input idx =>
        have hmem : idx ∈ c.program.wireSupport (Wire.gate r) := by
          rw [hsupp, Program.wireSupport_input]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self idx)
        have hlt : idx.val < 64 := by
          by_contra hge
          exact hr ⟨idx, hmem, by omega⟩
        refine Or.inl ⟨⟨idx.val, hlt⟩, ?_⟩
        congr 1
      | gate j =>
        have hjlt : j < r := hv'lt j rfl
        have hng : ¬ wireUsesGuess c (Wire.gate j) := by
          rintro ⟨t, ht, hge⟩
          exact hr ⟨t, by rw [hsupp]; exact Finset.mem_union_right _ ht, hge⟩
        by_cases ho : wireUsesObs c (Wire.gate j)
        · exact Or.inr ⟨j, rfl, hjlt, Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hng⟩)⟩
        · exact Or.inr ⟨j, rfl, hjlt, Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hng⟩)⟩

/--
An earlier constant/obs-only gate in a cone of size at most 1 is a constant, an
XOR of two observation bits, or an AND of two observation bits.
-/
lemma guessFree_cone_atom {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r s : Fin c.size)
    (hs : s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (hsmall : ((G_const c ∪ G_obs c).filter (fun t => t < r)).card ≤ 1) :
    (s ∈ G_const c ∧ ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) = b) ∨
    (∃ i j : Fin 64, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) =
          (x (Fin.castAdd D i) ^^ x (Fin.castAdd D j))) ∨
    (∃ i j : Fin 64, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) =
          (x (Fin.castAdd D i) && x (Fin.castAdd D j))) := by
  have hsF : s < r := (Finset.mem_filter.mp hs).2
  have hsG : s ∈ G_const c ∪ G_obs c := (Finset.mem_filter.mp hs).1
  have hng : ¬ wireUsesGuess c (Wire.gate s) := by
    rcases Finset.mem_union.mp hsG with h | h
    · exact (Finset.mem_filter.mp h).2.2
    · exact (Finset.mem_filter.mp h).2.2
  rcases guessFree_gate_cases c s hng with ⟨hemp, b, hb⟩ | ⟨isXor, u, u', htr, hu, hu'⟩
  · left
    refine ⟨?_, b, hb⟩
    have hno : ¬ wireUsesObs c (Wire.gate s) := by
      rintro ⟨i, hi, _⟩
      rw [hemp] at hi
      exact Finset.notMem_empty i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno, hng⟩
  · have hnotGate : ∀ w : Wire (64 + D) c.size,
        ((∃ i : Fin 64, w = Wire.input (Fin.castAdd D i)) ∨
          ∃ j : Fin c.size, w = Wire.gate j ∧ j < s ∧
            j ∈ G_const c ∪ G_obs c) →
        ∃ i : Fin 64, w = Wire.input (Fin.castAdd D i) := by
      intro w hw
      rcases hw with h | ⟨j, rfl, hjlt, hjG⟩
      · exact h
      · have hjF : j ∈ (G_const c ∪ G_obs c).filter (fun t => t < r) :=
          Finset.mem_filter.mpr ⟨hjG, lt_trans hjlt hsF⟩
        have := (Finset.card_le_one.mp hsmall) j hjF s hs
        exact absurd (this ▸ hjlt) (lt_irrefl _)
    obtain ⟨i, hi⟩ := hnotGate u hu
    obtain ⟨j, hj⟩ := hnotGate u' hu'
    subst hi; subst hj
    cases isXor with
    | false =>
      right; right
      refine ⟨i, j, fun x => ?_⟩
      simpa [Program.trace_input] using htr x
    | true =>
      right; left
      refine ⟨i, j, fun x => ?_⟩
      simpa [Program.trace_input] using htr x

/--
An obs-only gate with at most one earlier constant/obs-only gate computes an
obs-affine form of length ≤ 3, an AND with an observation bit, or
`(x_i ∧ x_j) ⊕ x_l`.
-/
lemma obsGate_small_cone_shapes {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 3 ∧
        (b = true → ∃ s ∈ G_const c, s < r) ∧
        ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Wire.gate r) =
            L.foldr (fun i acc => x (Fin.castAdd D i) ^^ acc) b) ∨
    (∃ (i : Fin 64) (Y : (Fin (64 + D) → Bool) → Bool), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Wire.gate r) =
            (x (Fin.castAdd D i) && Y x)) ∨
    (∃ (i j l : Fin 64), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Wire.gate r) =
            ((x (Fin.castAdd D i) && x (Fin.castAdd D j)) ^^ x (Fin.castAdd D l))) := by
  have hrmem := Finset.mem_filter.mp hr
  have hng : ¬ wireUsesGuess c (Wire.gate r) := hrmem.2.2
  have ho : wireUsesObs c (Wire.gate r) := hrmem.2.1
  rcases guessFree_gate_cases c r hng with ⟨hemp, _⟩ | ⟨isXor, v, v', htr, hv, hv'⟩
  · obtain ⟨i, hi, _⟩ := ho
    rw [hemp] at hi
    exact absurd hi (Finset.notMem_empty i)
  · -- classify each argument as an observation input or a cone gate
    let I (w : Wire (64 + D) c.size) : Prop :=
      ∃ i : Fin 64, w = Wire.input (Fin.castAdd D i)
    let Gt (w : Wire (64 + D) c.size) : Prop :=
      ∃ s : Fin c.size, w = Wire.gate s ∧
        s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r)
    have hvI : I v ∨ Gt v := by
      rcases hv with h | ⟨j, rfl, hjlt, hjG⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, rfl, Finset.mem_filter.mpr ⟨hjG, hjlt⟩⟩
    have hv'I : I v' ∨ Gt v' := by
      rcases hv' with h | ⟨j, rfl, hjlt, hjG⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, rfl, Finset.mem_filter.mpr ⟨hjG, hjlt⟩⟩
    have hIn : ∀ (x : Fin (64 + D) → Bool) (i : Fin 64),
        c.program.trace gf2Interp x (Wire.input (Fin.castAdd D i)) =
          x (Fin.castAdd D i) :=
      fun x i => Program.trace_input c.program gf2Interp x _
    have hfalse : ¬ (false = true) := by decide
    -- XOR of an observation input with a cone gate, independent of argument order.
    have hxor_obs_cone (l : Fin 64) (s' : Fin c.size)
        (hsF' : s' ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
        (htr' : ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Wire.gate r) =
            (x (Fin.castAdd D l) ^^ c.program.trace gf2Interp x (Wire.gate s'))) :
        (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 3 ∧
            (b = true → ∃ s ∈ G_const c, s < r) ∧
            ∀ x : Fin (64 + D) → Bool,
              c.program.trace gf2Interp x (Wire.gate r) =
                L.foldr (fun i acc => x (Fin.castAdd D i) ^^ acc) b) ∨
        (∃ (i : Fin 64) (Y : (Fin (64 + D) → Bool) → Bool), ∀ x : Fin (64 + D) → Bool,
              c.program.trace gf2Interp x (Wire.gate r) =
                (x (Fin.castAdd D i) && Y x)) ∨
        (∃ (i j l : Fin 64), ∀ x : Fin (64 + D) → Bool,
              c.program.trace gf2Interp x (Wire.gate r) =
                ((x (Fin.castAdd D i) && x (Fin.castAdd D j)) ^^ x (Fin.castAdd D l))) := by
      rcases guessFree_cone_atom c r s' hsF' hsmall with ⟨hsC, b, hb⟩ | ⟨i, j, hx⟩ | ⟨i, j, ha⟩
      · left
        refine ⟨[l], b, by simp, fun _ => ⟨s', hsC, (Finset.mem_filter.mp hsF').2⟩, fun x => ?_⟩
        have := htr' x
        simp [hb] at this
        simpa using this
      · left
        refine ⟨[l, i, j], false, by simp, fun h => (hfalse h).elim, fun x => ?_⟩
        have := htr' x
        simp [hx] at this
        simpa [Bool.xor_assoc] using this
      · right; right
        refine ⟨i, j, l, fun x => ?_⟩
        have := htr' x
        simp [ha] at this
        exact this.trans (Bool.xor_comm _ _)
    by_cases hand : isXor = false
    · rcases hvI with ⟨i, hi⟩ | ⟨s, hs, hsF⟩
      · right; left
        refine ⟨i, fun x => c.program.trace gf2Interp x v', fun x => ?_⟩
        have := htr x
        simp [hand, hi, hIn] at this
        exact this
      · rcases hv'I with ⟨l, hl⟩ | ⟨s', hs', hsF'⟩
        · right; left
          refine ⟨l, fun x => c.program.trace gf2Interp x v, fun x => ?_⟩
          have := htr x
          simp [hand, hl, hIn] at this
          exact this.trans (Bool.and_comm _ _)
        · have hsEq : s = s' := (Finset.card_le_one.mp hsmall) s hsF s' hsF'
          subst hsEq
          rcases guessFree_cone_atom c r s hsF hsmall with ⟨hsC, b, hb⟩ | ⟨i, j, hx⟩ | ⟨i, j, ha⟩
          · left
            refine ⟨[], b, by simp, fun _ => ⟨s, hsC, (Finset.mem_filter.mp hsF).2⟩, fun x => ?_⟩
            have := htr x
            simp [hand, hs, hs', hb] at this
            simpa using this
          · left
            refine ⟨[i, j], false, by simp, fun h => (hfalse h).elim, fun x => ?_⟩
            have := htr x
            simp [hand, hs, hs', hx] at this
            simpa [Bool.and_self] using this
          · right; left
            refine ⟨i, fun x => x (Fin.castAdd D j), fun x => ?_⟩
            have := htr x
            simp [hand, hs, hs', ha] at this
            simpa [Bool.and_self] using this
    · have hxor : isXor = true := by cases isXor <;> simp_all
      rcases hvI with ⟨l, hl⟩ | ⟨s, hs, hsF⟩
      · rcases hv'I with ⟨j, hj⟩ | ⟨s', hs', hsF'⟩
        · left
          refine ⟨[l, j], false, by simp, fun h => (hfalse h).elim, fun x => ?_⟩
          have := htr x
          simp [hxor, hl, hj, hIn] at this
          simpa using this
        · exact hxor_obs_cone l s' hsF' (fun x => by
            have := htr x
            simp [hxor, hl, hs', hIn] at this
            exact this)
      · rcases hv'I with ⟨l, hl⟩ | ⟨s', hs', hsF'⟩
        · exact hxor_obs_cone l s hsF (fun x => by
            have := htr x
            simp [hxor, hs, hl, hIn] at this
            exact this.trans (Bool.xor_comm _ _))
        · have hsEq : s = s' := (Finset.card_le_one.mp hsmall) s hsF s' hsF'
          subst hsEq
          left
          refine ⟨[], false, by simp, fun h => (hfalse h).elim, fun x => ?_⟩
          have := htr x
          simp [hxor, hs, hs'] at this
          simpa using this

lemma obsGate_cone_output_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = .gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r := by
  choose gw hgw using hinv
  have hH : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w)) (.gate r) =
      w.getLsbD k.val := by
    intro w
    rw [← hout]
    exact invert_output_bit obs rs c gw hgw w k
  have hIN := fun w i => inputWires_obs_bit rs (obs w) (gw w) i
  rcases obsGate_small_cone_shapes c r hr hsmall with
      ⟨L, b, hL, hb, hf⟩ | ⟨i, Y, hf⟩ | ⟨i, j, l, hf⟩
  · obtain ⟨hk4, hbt⟩ := obs_affine_ne_bit obs hobs L (by omega) b k hk (fun w => by
      rw [← hH w, hf]; simp only [hIN])
    exact ⟨hk4, hb hbt⟩
  · exact absurd (fun w => by rw [← hH w, hf, hIN])
      (obs_and_ne_highBit obs hobs i k hk (fun w => Y (inputWires rs (obs w) (gw w))))
  · exfalso
    by_cases h5 : 5 ≤ k.val
    · obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_hi l i
      have hw := (hH (seed64 s)).symm.trans (hf (inputWires rs (obs (seed64 s)) (gw (seed64 s))))
      simp only [hIN, hs2, seed64_getLsbD_hi s k.val h5 k.isLt, Bool.false_and, Bool.false_xor] at hw
      rw [← hw] at hs1; simp at hs1
    · have hk4 : k.val = 4 := by omega
      obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_w4 l i
      have hw := (hH (seed64 s)).symm.trans (hf (inputWires rs (obs (seed64 s)) (gw (seed64 s))))
      simp only [hIN, hs2, hk4, Bool.false_and, Bool.false_xor] at hw
      rw [← hw] at hs1; simp at hs1

/-- A gate evaluates as its line applied to the traces of its arguments. -/
lemma program_trace_gate {n g : ℕ} (p : Program gf2Sig n g)
    (x : Fin n → Bool) (r : Fin g) :
    p.trace gf2Interp x (Wire.gate r) =
      gf2Interp (p.lines r).op (fun a => p.trace gf2Interp x ((p.lines r).wires a)) := by
  show p.eval gf2Interp x r = _
  rw [← Program.lines_eval]
  rfl

/-- Support of a gate is the union of the supports of its arguments. -/
lemma program_wireSupport_gate {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) :
    p.wireSupport (Wire.gate r) =
      Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) := by
  show p.eval _ _ r = _
  rw [← Program.lines_eval]
  rfl

/--
Each atom (`o_i`, `w_4`, or a constant) is an obs-affine form of length at most 1.
`w_4` uses `o_4 ⊕ 1` via `low_eq4`.
-/
lemma atom_obs_affine (obs : u64 → u64)
    (hlow4 : ∀ w : u64, (obs w).getLsbD 4 = !(w.getLsbD 4))
    (A : u64 → Bool)
    (hA : (∃ i : Fin 64, ∀ w : u64, A w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, A w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A w = b) :
    ∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 1 ∧
      ∀ w : u64, A w = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b := by
  rcases hA with ⟨i, hi⟩ | h4 | ⟨b, hb⟩
  · exact ⟨[i], false, by simp, fun w => by simp [hi]⟩
  · refine ⟨[⟨4, by norm_num⟩], true, by simp, fun w => ?_⟩
    simp only [List.foldr_cons, List.foldr_nil, h4]
    rw [hlow4]
    cases w.getLsbD 4 <;> rfl
  · exact ⟨[], b, by simp, fun w => hb w⟩

/-- An XOR of two length-≤1 obs-affine forms is an obs-affine form of length ≤ 2. -/
lemma obs_affine_xor (obs : u64 → u64)
    (L₀ L₁ : List (Fin 64)) (b₀ b₁ : Bool)
    (h₀ : L₀.length ≤ 1) (h₁ : L₁.length ≤ 1) :
    (L₀ ++ L₁).length ≤ 2 ∧
      ∀ w : u64,
        ((L₀.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b₀) ^^
          (L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b₁)) =
        (L₀ ++ L₁).foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (b₀ ^^ b₁) := by
  have hfx : ∀ (L : List (Fin 64)) (b : Bool) (w : u64),
      L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b =
        (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^ b) := by
    intro L b w
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.foldr_cons, ih, List.foldr_cons, Bool.xor_assoc]
  refine ⟨by simp [List.length_append]; omega, fun w => ?_⟩
  rw [hfx L₀ b₀ w, hfx L₁ b₁ w, List.foldr_append]
  rw [hfx L₀ (L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (b₀ ^^ b₁)) w]
  rw [hfx L₁ (b₀ ^^ b₁) w]
  simp [Bool.xor_left_comm]

/--
A GF(2) gate whose arguments are atoms `o_i`, `w_4`, or constants never computes
a bit `w_k` with `k ≥ 5`. XOR reduces to an obs-affine form; AND with an obs bit
is killed by the AND fact; AND of `w_4`/constants is invariant between `0` and
`2^k`.
-/
lemma gf2Gate_atoms_ne_highBit (obs : u64 → u64)
    (hlow4 : ∀ w : u64, (obs w).getLsbD 4 = !(w.getLsbD 4))
    (hAff : ∀ (L : List (Fin 64)), L.length ≤ 4 → ∀ (b : Bool) (k : Fin 64), 4 ≤ k.val →
      (∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) →
      k.val = 4 ∧ b = true)
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (k : Fin 64) (hk : 5 ≤ k.val) (op : Gf2Op) (A : Fin (gf2Sig.Arity op) → u64 → Bool)
    (hA : ∀ a, (∃ i : Fin 64, ∀ w : u64, A a w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, A a w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A a w = b)
    (h : ∀ w : u64, gf2Interp op (fun a => A a w) = w.getLsbD k.val) : False := by
  have h0k : (0#64).getLsbD k.val = false := by simp
  have htpk : (BitVec.twoPow 64 k.val).getLsbD k.val = true := by
    rw [BitVec.getLsbD_twoPow]
    simp [k.isLt]
  have htp4 : (BitVec.twoPow 64 k.val).getLsbD 4 = false := by
    rw [BitVec.getLsbD_twoPow]
    simp
    omega
  have hinv : ∀ a,
      ((∀ w : u64, A a w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A a w = b) →
        A a 0#64 = A a (BitVec.twoPow 64 k.val) := by
    intro a ha
    rcases ha with h4 | ⟨b, hb⟩
    · rw [h4, h4, BitVec.getLsbD_zero, htp4]
    · rw [hb, hb]
  cases op with
  | const b0 =>
    have h0 := h 0#64
    have htp := h (BitVec.twoPow 64 k.val)
    simp [gf2Interp] at h0 htp
    exact Bool.noConfusion (h0.symm.trans htp)
  | xor =>
    let a0 : Fin 2 := ⟨0, by decide⟩
    let a1 : Fin 2 := ⟨1, by decide⟩
    obtain ⟨L0, b0, hL0, hf0⟩ := atom_obs_affine obs hlow4 (A a0) (hA a0)
    obtain ⟨L1, b1, hL1, hf1⟩ := atom_obs_affine obs hlow4 (A a1) (hA a1)
    obtain ⟨hlen, hxor⟩ := obs_affine_xor obs L0 L1 b0 b1 hL0 hL1
    have hform : ∀ w : u64,
        (L0 ++ L1).foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (b0 ^^ b1) =
          w.getLsbD k.val := by
      intro w
      have := h w
      change (A a0 w ^^ A a1 w) = w.getLsbD k.val at this
      rw [hf0, hf1, hxor] at this
      exact this
    have := hAff (L0 ++ L1) (by omega) (b0 ^^ b1) k (by omega) hform
    omega
  | and =>
    let a0 : Fin 2 := ⟨0, by decide⟩
    let a1 : Fin 2 := ⟨1, by decide⟩
    have hand : ∀ w : u64, (A a0 w && A a1 w) = w.getLsbD k.val := by
      intro w
      have := h w
      change (A a0 w && A a1 w) = w.getLsbD k.val at this
      exact this
    rcases hA a0 with ⟨i, hi⟩ | h40 | ⟨b0, hb0⟩
    · exact hAnd i k (by omega) (A a1) (fun w => by rw [← hi w]; exact hand w)
    · rcases hA a1 with ⟨i, hi⟩ | h41 | ⟨b1, hb1⟩
      · exact hAnd i k (by omega) (A a0) (fun w => by
          rw [← hi w, Bool.and_comm]; exact hand w)
      · have h0 := hand 0#64
        have htp := hand (BitVec.twoPow 64 k.val)
        have e0 := hinv a0 (Or.inl h40)
        have e1 := hinv a1 (Or.inl h41)
        rw [h0k] at h0
        rw [htpk] at htp
        rw [e0, e1, htp] at h0
        exact Bool.noConfusion h0
      · have h0 := hand 0#64
        have htp := hand (BitVec.twoPow 64 k.val)
        have e0 := hinv a0 (Or.inl h40)
        have e1 := hinv a1 (Or.inr ⟨b1, hb1⟩)
        rw [h0k] at h0
        rw [htpk] at htp
        rw [e0, e1, htp] at h0
        exact Bool.noConfusion h0
    · rcases hA a1 with ⟨i, hi⟩ | h41 | ⟨b1, hb1⟩
      · exact hAnd i k (by omega) (A a0) (fun w => by
          rw [← hi w, Bool.and_comm]; exact hand w)
      · have h0 := hand 0#64
        have htp := hand (BitVec.twoPow 64 k.val)
        have e0 := hinv a0 (Or.inr ⟨b0, hb0⟩)
        have e1 := hinv a1 (Or.inl h41)
        rw [h0k] at h0
        rw [htpk] at htp
        rw [e0, e1, htp] at h0
        exact Bool.noConfusion h0
      · have h0 := hand 0#64
        have htp := hand (BitVec.twoPow 64 k.val)
        have e0 := hinv a0 (Or.inr ⟨b0, hb0⟩)
        have e1 := hinv a1 (Or.inr ⟨b1, hb1⟩)
        rw [h0k] at h0
        rw [htpk] at htp
        rw [e0, e1, htp] at h0
        exact Bool.noConfusion h0

/--
Along inverting guesses, every argument of a guess-free line whose gate
arguments are the bit-4 output gate or `const` lines evaluates to an atom
`o_i`, `w_4`, or a constant.
-/
lemma w4ConstGate_arg_atoms (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
    (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w)
    (r : Fin c.size)
    (hr : ¬ wireUsesGuess c (Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Wire.gate j →
      c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b)
    (a : Fin (gf2Sig.Arity (c.program.lines r).op)) :
    (∃ i : Fin 64, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        ((c.program.lines r).wires a) = (obs w).getLsbD i.val) ∨
    (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        ((c.program.lines r).wires a) = w.getLsbD 4) ∨
    ∃ b : Bool, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        ((c.program.lines r).wires a) = b := by
  have hout := fun m w => invert_output_bit obs rs c gw hgw w m
  cases hv : (c.program.lines r).wires a with
  | input i =>
    have hiMem : i ∈ c.program.wireSupport (Wire.gate r) := by
      rw [program_wireSupport_gate, Finset.mem_biUnion]
      refine ⟨a, Finset.mem_univ a, ?_⟩
      rw [hv, Program.wireSupport_input]
      exact Finset.mem_singleton_self i
    have hi : i.val < 64 := by
      by_contra hge
      exact hr ⟨i, hiMem, by omega⟩
    refine Or.inl ⟨⟨i.val, hi⟩, fun w => ?_⟩
    rw [Program.trace_input]
    change inputWires rs (obs w) (gw w) i = (obs w).getLsbD i.val
    have hiEq : i = Fin.castAdd (digitWidth rs) (⟨i.val, hi⟩ : Fin 64) := Fin.ext rfl
    rw [hiEq, inputWires_castAdd]
    rfl
  | gate j =>
    rcases hargs a j hv with h4 | ⟨b, hb⟩
    · refine Or.inr (Or.inl fun w => ?_)
      have := hout 4 w
      rw [h4] at this
      exact this
    · refine Or.inr (Or.inr ⟨b, fun w => ?_⟩)
      rw [program_trace_gate]
      have key : ∀ (op : Gf2Op) (args : Fin (gf2Sig.Arity op) → Bool),
          op = Gf2Op.const b → gf2Interp op args = b := by
        rintro op args rfl
        rfl
      exact key _ _ hb

/--
A guess-free gate whose arguments are the bit-4 output gate or constant lines
cannot output a bit `k ≥ 5`.
-/
theorem obsGate_after_w4_not_high (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 5 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Wire.gate r)
    (hr : ¬ wireUsesGuess c (Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Wire.gate j →
      c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b) :
    False := by
  choose gw hgw using hinv
  have hH : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
      (Wire.gate r) = w.getLsbD k.val := by
    intro w
    rw [← hout]
    exact invert_output_bit obs rs c gw hgw w k
  exact gf2Gate_atoms_ne_highBit obs hobs.low_eq4 (obs_affine_ne_bit obs hobs)
    (obs_and_ne_highBit obs hobs) k hk (c.program.lines r).op
    (fun a w => c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
      ((c.program.lines r).wires a))
    (fun a => w4ConstGate_arg_atoms obs rs c gw hgw r hr hargs a)
    (fun w => (program_trace_gate c.program (inputWires rs (obs w) (gw w)) r).symm.trans (hH w))

theorem obsGates_three_high_card_le_one (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Wire.input i → i.val < 64 → k.val < 4) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1 :=
by
  set T := (S_obs c).filter (fun k => 4 ≤ k.val) with hT
  have hTgate : ∀ k ∈ T, ∃ r ∈ G_obs c, c.outputs k = Wire.gate r := by
    intro k hk
    obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
    have hmem := (Finset.mem_filter.mp hkS).2
    cases hok : c.outputs k with
    | input i =>
      exfalso
      rw [hok] at hmem
      obtain ⟨⟨i', hi', hlt⟩, _⟩ := hmem
      rw [Program.wireSupport_input, Finset.mem_singleton] at hi'
      subst hi'
      have := hlow k i' hok hlt
      omega
    | gate r =>
      rw [hok] at hmem
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩

  have hsupp : ∀ r : Fin c.size, c.program.wireSupport (Wire.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
    intro r
    show c.program.eval _ _ r = _
    rw [← Program.lines_eval]
    rfl

  have key : ∀ (ka kb : Fin 64) (ra rb : Fin c.size), ka ∈ T → kb ∈ T → ka ≠ kb →
      c.outputs ka = Wire.gate ra → c.outputs kb = Wire.gate rb →
      ra ∈ G_obs c → rb ∈ G_obs c → ra < rb → False := by
    intro ka kb ra rb hka hkb hkab houta houtb hra hrb hlt
    have hlt' : ra.val < rb.val := hlt
    have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt hsize

    have hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < ra)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs s' hs'
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)

    obtain ⟨hka4, κ, hκ, hκlt⟩ := obsGate_cone_output_four obs hobs rs c hinv ka
      (Finset.mem_filter.mp hka).2 ra houta hra hsmall
    have hκlt' : κ.val < ra.val := hκlt

    have hκ0 : κ.val = 0 := by omega
    have hra1 : ra.val = 1 := by omega
    have hrb2 : rb.val = 2 := by omega

    have hkb5 : 5 ≤ kb.val := by
      have h4 : 4 ≤ kb.val := (Finset.mem_filter.mp hkb).2
      by_contra hcon
      exact hkab (Fin.ext (by omega))

    have hκconst : ∃ b, (c.program.lines κ).op = Gf2Op.const b := by
      have hκmem := (Finset.mem_filter.mp hκ).2
      have hall : ∀ a : Fin (gf2Sig.Arity (c.program.lines κ).op), False := by
        intro a
        cases hw : (c.program.lines κ).wires a with
        | input i =>
          have hi : i ∈ c.program.wireSupport (Wire.gate κ) := by
            rw [hsupp κ, Finset.mem_biUnion]
            refine ⟨a, Finset.mem_univ a, ?_⟩
            rw [hw, Program.wireSupport_input]
            exact Finset.mem_singleton_self i
          by_cases hi64 : i.val < 64
          · exact hκmem.1 ⟨i, hi, hi64⟩
          · exact hκmem.2 ⟨i, hi, by omega⟩
        | gate j =>
          have hj : j.val < κ.val := program_wire_gate_lt c.program κ a j hw
          omega
      revert hall
      generalize (c.program.lines κ).op = op
      intro hall
      cases op with
      | const b => exact ⟨b, rfl⟩
      | xor => exact (hall ⟨0, Nat.zero_lt_two⟩).elim
      | and => exact (hall ⟨0, Nat.zero_lt_two⟩).elim

    have hargs : ∀ a (j : Fin c.size), (c.program.lines rb).wires a = Wire.gate j →
        c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b := by
      intro a j hj
      have hjlt : j.val < rb.val := program_wire_gate_lt c.program rb a j hj
      by_cases hj1 : j.val = 1
      · left
        have hjra : j = ra := Fin.ext (by omega)
        have hka' : ka = 4 := Fin.ext (by rw [hka4]; rfl)
        rw [← hka', houta, hjra]
      · right
        have hjκ : j = κ := Fin.ext (by omega)
        rw [hjκ]
        exact hκconst

    exact obsGate_after_w4_not_high obs hobs rs c hinv kb hkb5 rb houtb
      (Finset.mem_filter.mp hrb).2.2 hargs

  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  by_contra hne12
  obtain ⟨r₁, hr₁, ho₁⟩ := hTgate k₁ hk₁
  obtain ⟨r₂, hr₂, ho₂⟩ := hTgate k₂ hk₂
  rcases lt_trichotomy r₁ r₂ with h | h | h
  · exact key k₁ k₂ r₁ r₂ hk₁ hk₂ hne12 ho₁ ho₂ hr₁ hr₂ h
  · subst h
    exact hne12 (hinj (ho₁.trans ho₂.symm))
  · exact key k₂ k₁ r₂ r₁ hk₂ hk₁ (Ne.symm hne12) ho₂ ho₁ hr₂ hr₁ h

/--
An inverting circuit of size at most 3 is injective, has no constant output,
and satisfies `2^{|S_guess|} ≤ rs.prod`. Observation inputs only produce bits
`< 4`, a high obs-only output needs a constant gate, and three constant/obs-only
gates cannot cover the high bits. The remaining cases are the two mixed regimes.
-/
lemma obsOnly_gate_bounds (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3 ∧ (G_mix c).card = 3 ∧
      (G_const c).card = 0 ∧ (G_obs c).card = 0 ∧ (G_guess c).card = 0)) :=
by
  obtain ⟨hinj, hne, hcap⟩ := circuitInverts_basic obs rs c hinv
  have hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Wire.input i → i.val < 64 → k.val < 4 :=
    fun k i hk hi => obsInput_output_lt_four obs hobs rs c hinv k i hk hi
  have hsum := output_classes_card c hne
  have hmix := S_mix_card_le c hinj
  have hTgate := high_obs_output_is_gate c hlow
  have hT := high_obs_card_le c hinj hlow
  have hobsT := S_obs_card_le_four_add_high c
  have hG := gate_classes_card c

  have hS58 : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hcap.trans hle)
  refine ⟨hinj, hne, hcap, ?_⟩
  set T := (S_obs c).filter (fun k => 4 ≤ k.val) with hTdef

  have hlowObs : ∀ k ∈ S_obs c, k ∉ T → k.val < 4 := by
    intro k hk hkT
    by_contra h
    exact hkT (Finset.mem_filter.mpr ⟨hk, by omega⟩)
  by_cases hA : 3 ≤ (G_const c).card + (G_obs c).card
  ·
    exfalso
    have hT1 : T.card ≤ 1 :=
      obsGates_three_high_card_le_one obs hobs rs c hsize hinv hinj hlow
    omega
  ·

    have hC1 : ∀ k ∈ T, k.val = 4 ∧ 1 ≤ (G_const c).card := by
      intro k hk
      obtain ⟨r, hr, hout⟩ := hTgate k hk
      have hk4 : 4 ≤ k.val := (Finset.mem_filter.mp hk).2
      have hsub : (G_const c ∪ G_obs c).filter (fun s => s < r) ⊆
          (G_const c ∪ G_obs c).erase r := by
        intro s hs
        rw [Finset.mem_filter] at hs
        exact Finset.mem_erase.mpr ⟨ne_of_lt hs.2, hs.1⟩
      have hrmem : r ∈ G_const c ∪ G_obs c := Finset.mem_union_right _ hr
      have hcard1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hrmem] at hcard1
      have hunion := Finset.card_union_le (G_const c) (G_obs c)
      have hpos' := Finset.card_pos.mpr ⟨r, hrmem⟩
      obtain ⟨hk4', s, hs, _⟩ :=
        obsGate_cone_output_four obs hobs rs c hinv k hk4 r hout hr (by omega)
      exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
    by_cases hTne : T.Nonempty
    ·
      obtain ⟨k₀, hk₀⟩ := hTne
      have hnc : 1 ≤ (G_const c).card := (hC1 k₀ hk₀).2
      have hT1 : T.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext (by rw [(hC1 a ha).1, (hC1 b hb).1])
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
      have hsub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) := by
        intro k hk
        by_cases hkT : k ∈ T
        · have h4 := (hC1 k hkT).1
          have : k = 4 := Fin.ext h4
          simp [this]
        · have h4 := hlowObs k hk hkT
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
      have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide
      have hSobs5 : (S_obs c).card = 5 := by
        have := Finset.card_le_card hsub
        omega
      left
      refine ⟨by omega, Or.inl ⟨?_, by omega, by omega, by omega, by omega, by omega⟩⟩
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    ·
      rw [Finset.not_nonempty_iff_eq_empty] at hTne
      have hTcard : T.card = 0 := by rw [hTne]; rfl
      have hsub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := by
        intro k hk
        have hkT : k ∉ T := by rw [hTne]; exact Finset.notMem_empty k
        have h4 := hlowObs k hk hkT
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      have hcard4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
      by_cases h58 : (S_guess c).card = 58
      · left
        exact ⟨h58, Or.inr ⟨hsub, by omega⟩⟩
      · right
        have hSobs4 : (S_obs c).card = 4 := by
          have := Finset.card_le_card hsub
          omega
        refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega, by omega, by omega,
          by omega, by omega, by omega⟩


/-- Bit `k` of `2^k` is set. -/
lemma twoPow_getLsbD_self (k : Fin 64) :
    (BitVec.twoPow 64 k.val).getLsbD k.val = true := by
  rw [BitVec.getLsbD_twoPow]
  simp [k.isLt]

/-- Bit `m ≠ k` of `2^k` is clear. -/
lemma twoPow_getLsbD_ne (k m : Fin 64) (h : m ≠ k) :
    (BitVec.twoPow 64 k.val).getLsbD m.val = false := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.val_ne_of_ne h.symm]

/--
If outputs are injective, every mixed output is a gate, and there are at least
as many mixed outputs as gates, then every gate is a mixed output.
-/
lemma card57_mix_outputs_onto_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hmixGate : ∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = Wire.gate r)
    (hcard : c.size ≤ (S_mix c).card) :
    ∀ r : Fin c.size, ∃ x ∈ S_mix c, c.outputs x = Wire.gate r := by
  classical
  let T := (S_mix c).image c.outputs
  let Gs : Finset (Wire (64 + D) c.size) :=
    (Finset.univ : Finset (Fin c.size)).image
      (Wire.gate (inputCount := 64 + D))
  have hsub : T ⊆ Gs := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨r, hr⟩ := hmixGate k hk
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
  have hT : T.card = (S_mix c).card := Finset.card_image_of_injective _ hinj
  have hG : Gs.card = c.size := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h),
      Finset.card_univ, Fintype.card_fin]
  have heq : T = Gs := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro r
  have : Wire.gate r ∈ T := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  obtain ⟨x, hx, hxo⟩ := Finset.mem_image.mp this
  exact ⟨x, hx, hxo⟩

/--
If outputs are injective and every guess-only output is a guess input wire,
then `|S_guess| ≤ |guessInIndices|`.
-/
lemma card57_guess_outputs_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hguessIn : ∀ k ∈ S_guess c, ∃ j : Fin D,
      c.outputs k = Wire.input (Fin.natAdd 64 j)) :
    (S_guess c).card ≤ (guessInIndices c).card := by
  classical
  let φ : Fin D → Wire (64 + D) c.size :=
    fun j => Wire.input (Fin.natAdd 64 j)
  have hsub : (S_guess c).image c.outputs ⊆ (guessInIndices c).image φ := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j, hj⟩ := hguessIn k hk
    have hjmem : j ∈ guessInIndices c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, hj⟩
    exact Finset.mem_image.mpr ⟨j, hjmem, hj.symm⟩
  calc (S_guess c).card
      = ((S_guess c).image c.outputs).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((guessInIndices c).image φ).card := Finset.card_le_card hsub
    _ ≤ (guessInIndices c).card := Finset.card_image_le

/--
In the `|S_guess| = 57` regime, all three gates are mixed outputs of bits `≥ 4`,
each copied guess input is an output bit `≥ 4`, and at least 57 guess inputs
are copied to outputs.
-/
theorem card57_output_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64) (hsize : c.size = 3)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGguess : (G_guess c).card = 0) :
    (∀ r : Fin c.size, ∃ x : Fin 64, 4 ≤ x.val ∧
        c.outputs x = Wire.gate r ∧
        wireUsesObs c (Wire.gate r) ∧
        wireUsesGuess c (Wire.gate r)) ∧
    (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
        c.outputs m = Wire.input (Fin.natAdd 64 j)) ∧
    57 ≤ (guessInIndices c).card := by
  have hge4 : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val := by
    intro k hg
    have hnot : k ∉ S_obs c := by
      intro hk
      exact (Finset.mem_filter.mp hk).2.2 hg
    rw [hobsSet] at hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hnot
    omega
  have hmixGate : ∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = Wire.gate r := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | gate r => exact ⟨r, rfl⟩
    | input ι =>
      rw [hok, wireUsesObs_input, wireUsesGuess_input] at hmem
      omega
  have hguessIn := S_guess_is_guess_input c (Finset.card_eq_zero.mp hGguess)
  refine ⟨?_, ?_, ?_⟩
  · intro r
    obtain ⟨x, hx, hxo⟩ :=
      card57_mix_outputs_onto_gates c hinj hmixGate (by omega) r
    have hmem := (Finset.mem_filter.mp hx).2
    refine ⟨x, hge4 x hmem.2, hxo, ?_, ?_⟩
    · rw [← hxo]; exact hmem.1
    · rw [← hxo]; exact hmem.2
  · intro j hj
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hj).2
    have hG : wireUsesGuess c (c.outputs m) := by
      rw [hm, wireUsesGuess_input]
      simp [Fin.natAdd]
    exact ⟨m, hge4 m hG, hm⟩
  · exact hguessCard ▸ card57_guess_outputs_card_le c hinj hguessIn


theorem card57_gate0_extra (obs : u64 → u64) {D : ℕ}
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
    (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a : Fin 64) (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (if isXor then ((obs w).getLsbD i.val ^^ U w j)
       else ((obs w).getLsbD i.val && U w j))) :
    ∃ i₀ : Fin 64, ∃ α₀ : Fin D, α₀ ∉ J ∧
      ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) :=
by
  cases isXor with
  | false =>

    exfalso
    exact hAnd i a ha (fun w => U w j) (fun w => by simpa using (hval w).symm)
  | true =>

    have hU : ∀ w : u64, U w j = (w.getLsbD a.val ^^ (obs w).getLsbD i.val) := by
      intro w
      have h := hval w
      simp only [↓reduceIte] at h
      rw [h]
      cases (obs w).getLsbD i.val <;> cases U w j <;> rfl
    have hO : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ U w j) := by
      intro w
      have h := hval w
      simp only [↓reduceIte] at h
      rw [h]
      cases (obs w).getLsbD i.val <;> cases U w j <;> rfl
    by_cases hjJ : j ∈ J
    ·
      exfalso
      obtain ⟨m, hm4, hma, hmw⟩ := hJ j hjJ
      exact hTwo i a m ha hm4 (Ne.symm hma) (fun w => by rw [hO w, hmw w])
    · exact ⟨i, j, hjJ, hU⟩


/--
Gate 1 of the card-57 regime uses an extra guess wire outside `J`, and that
wire equals `w_b ⊕ o_{i₁}` or `w_b ⊕ w_a`.
-/
theorem card57_gate1_extra (obs : u64 → u64) {D : ℕ}
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
    (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a b : Fin 64)
    (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (V : u64 → Option (Fin 64 ⊕ Fin D) → Bool)
    (hVnone : ∀ w : u64, V w none = w.getLsbD a.val)
    (hVobs : ∀ (w : u64) (i : Fin 64), V w (some (Sum.inl i)) = (obs w).getLsbD i.val)
    (hVguess : ∀ (w : u64) (j : Fin D), V w (some (Sum.inr j)) = U w j)
    (isXor : Bool) (d d' : Option (Fin 64 ⊕ Fin D))
    (hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨ (∃ i, d' = some (Sum.inl i)))
    (hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨ (∃ j, d' = some (Sum.inr j)))
    (hval : ∀ w : u64, w.getLsbD b.val =
      (if isXor then (V w d ^^ V w d') else (V w d && V w d'))) :
    ∃ α₁ : Fin D, α₁ ∉ J ∧
      ((∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
  let w0 : u64 := BitVec.twoPow 64 b.val
  have hw0b : w0.getLsbD b.val = true := twoPow_getLsbD_self b
  have hw0z : ∀ m : Fin 64, m ≠ b → w0.getLsbD m.val = false :=
    fun m hm => twoPow_getLsbD_ne b m hm
  have hxor_cancel : ∀ x y z : Bool, (x = (y ^^ z)) → (z = (x ^^ y)) := by
    intro x y z h; cases x <;> cases y <;> cases z <;> cases h <;> rfl
  have hobs_of_xor : ∀ x y z : Bool, (x = (y ^^ z)) → (y = (x ^^ z)) := by
    intro x y z h; cases x <;> cases y <;> cases z <;> cases h <;> rfl
  have hV : ∀ w e, V w e =
      match e with
      | none => w.getLsbD a.val
      | some (Sum.inl i) => (obs w).getLsbD i.val
      | some (Sum.inr j) => U w j := by
    intro w e
    cases e with
    | none => exact hVnone w
    | some s =>
      cases s with
      | inl i => exact hVobs w i
      | inr j => exact hVguess w j
  -- Commutativity lets every mirrored `(d, d')` / `(d', d)` pair share one argument.
  have hval_swap : ∀ w : u64, w.getLsbD b.val =
      (if isXor then (V w d' ^^ V w d) else (V w d' && V w d)) :=
    fun w => (hval w).trans (bool_bin_comm isXor (V w d) (V w d'))
  have hnone_none
      (hv : ∀ w : u64, w.getLsbD b.val =
        (if isXor then (w.getLsbD a.val ^^ w.getLsbD a.val)
         else (w.getLsbD a.val && w.getLsbD a.val))) : False := by
    cases isXor
    · have := hv w0
      simp at this
      change w0.getLsbD b.val = w0.getLsbD a.val at this
      rw [hw0b, hw0z a hab] at this
      exact Bool.noConfusion this
    · have := hv w0
      simp at this
      change w0.getLsbD b.val = false at this
      rw [hw0b] at this
      exact Bool.noConfusion this
  have hnone_obs (i' : Fin 64)
      (hv : ∀ w : u64, w.getLsbD b.val =
        (if isXor then (w.getLsbD a.val ^^ (obs w).getLsbD i'.val)
         else (w.getLsbD a.val && (obs w).getLsbD i'.val))) : False := by
    cases isXor
    · exact hAnd i' b hb (fun w => w.getLsbD a.val) (fun w => by
        have := hv w; simp at this; rw [Bool.and_comm]; exact this.symm)
    · exact hTwo i' a b ha hb hab (fun w => by
        have := hv w; simp at this
        exact (hxor_cancel _ _ _ this).trans (Bool.xor_comm _ _))
  have hnone_guess (j' : Fin D)
      (hv : ∀ w : u64, w.getLsbD b.val =
        (if isXor then (w.getLsbD a.val ^^ U w j')
         else (w.getLsbD a.val && U w j'))) :
      ∃ α₁ : Fin D, α₁ ∉ J ∧
        ((∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
         (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    cases isXor
    · exfalso
      have := hv w0
      simp at this
      change w0.getLsbD b.val = (w0.getLsbD a.val && U w0 j') at this
      rw [hw0b, hw0z a hab] at this
      simp at this
    · by_cases hj : j' ∈ J
      · exfalso
        obtain ⟨m, hm4, hmb, hmw⟩ := hJ j' hj
        have := hv w0
        simp [hmw] at this
        change w0.getLsbD b.val = (w0.getLsbD a.val ^^ w0.getLsbD m.val) at this
        rw [hw0b, hw0z a hab, hw0z m hmb] at this
        exact Bool.noConfusion this
      · refine ⟨j', hj, Or.inr fun w => ?_⟩
        have := hv w; simp at this
        exact hxor_cancel _ _ _ this
  have hobs_guess (i : Fin 64) (j' : Fin D)
      (hv : ∀ w : u64, w.getLsbD b.val =
        (if isXor then ((obs w).getLsbD i.val ^^ U w j')
         else ((obs w).getLsbD i.val && U w j'))) :
      ∃ α₁ : Fin D, α₁ ∉ J ∧
        ((∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
         (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    cases isXor
    · exact (hAnd i b hb (fun w => U w j') (fun w => by
        have := hv w; simp at this; exact this.symm)).elim
    · by_cases hj : j' ∈ J
      · exfalso
        obtain ⟨m, hm4, hmb, hmw⟩ := hJ j' hj
        exact hTwo i b m hb hm4 (Ne.symm hmb) (fun w => by
          have := hv w; simp [hmw] at this
          exact hobs_of_xor _ _ _ this)
      · refine ⟨j', hj, Or.inl ⟨i, fun w => ?_⟩⟩
        have := hv w; simp at this
        exact hxor_cancel _ _ _ this
  rcases d with _ | (i | j)
  · rcases d' with _ | (i' | j')
    · exact (hnone_none (fun w => by simpa [hV] using hval w)).elim
    · exact (hnone_obs i' (fun w => by simpa [hV] using hval w)).elim
    · exact hnone_guess j' (fun w => by simpa [hV] using hval w)
  · rcases d' with _ | (i' | j')
    · exact (hnone_obs i (fun w => by simpa [hV] using hval_swap w)).elim
    · exact (by simp at hguessUse)
    · exact hobs_guess i j' (fun w => by simpa [hV] using hval w)
  · rcases d' with _ | (i' | j')
    · exact hnone_guess j (fun w => by simpa [hV] using hval_swap w)
    · exact hobs_guess i' j (fun w => by simpa [hV] using hval_swap w)
    · exact (by simp at hobsUse)

/--
Close the card-57 regime: either the two extra guess wires coincide and the
resulting relation contradicts `hOne`/`hPair`, or all-ones forcing sets the
extra wire of gate 0 to `false` and contradicts `hB1`.
-/
theorem card57_close (obs : u64 → u64) {D : ℕ}
    (hOne : ∀ (i p : Fin 64), 4 ≤ p.val →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val)
    (hPair : ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val))
    (hB1 : ∀ i : Fin 64, ∃ r : Fin 16,
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false)
    (J : Finset (Fin D)) (hJcard : 57 ≤ J.card) (U : u64 → Fin D → Bool)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (i₀ : Fin 64) (α₀ α₁ : Fin D) (hα₀ : α₀ ∉ J) (hα₁ : α₁ ∉ J)
    (h0 : ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
    (h1 : (∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
          (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val)))
    (hforce : D ≤ 58 ∨
      ∀ w : u64, (∀ j ∈ J, U w j = true) → ∀ e : Fin D, e ∉ J → U w e = false) :
    False := by
  classical
  rcases hforce with hD | hF
  · have hne : α₀ ≠ α₁ := by
      intro heq
      subst heq
      rcases h1 with ⟨i₁, h1'⟩ | h1'
      · exact hPair i₀ i₁ a b ha hb hab (fun w => by
          have e := (h0 w).symm.trans (h1' w)
          revert e
          cases w.getLsbD a.val <;> cases w.getLsbD b.val <;>
            cases (obs w).getLsbD i₀.val <;> cases (obs w).getLsbD i₁.val <;> decide)
      · exact hOne i₀ b hb (fun w => by
          have e := (h0 w).symm.trans (h1' w)
          revert e
          cases w.getLsbD a.val <;> cases w.getLsbD b.val <;>
            cases (obs w).getLsbD i₀.val <;> decide)
    let S := insert α₀ (insert α₁ J)
    have hα₁J : (insert α₁ J).card = J.card + 1 := Finset.card_insert_of_notMem hα₁
    have hα₀ins : α₀ ∉ insert α₁ J := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hne h
      · exact hα₀ h
    have hS : S.card = J.card + 2 := by
      rw [Finset.card_insert_of_notMem hα₀ins, hα₁J]
    have hle : S.card ≤ D := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    omega
  · obtain ⟨r, hr⟩ := hB1 i₀
    let w : u64 := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val
    have hhigh : ∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = true :=
      fun p hp => allOnes_xor_ofNat_getLsbD_true p.isLt
        (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) hp
    have hJtrue : ∀ j ∈ J, U w j = true := by
      intro j hj
      obtain ⟨m, hm4, hmw⟩ := hJ j hj
      rw [hmw, hhigh m hm4]
    have hU0 : U w α₀ = false := hF w hJtrue α₀ hα₀
    rw [h0, hhigh a ha, hr] at hU0
    simp at hU0

/--
In the card-57 regime the three mixed gates output distinct high bits, and the
57 guess-only outputs are the guess inputs in `J`. Gate 0 is an observation bit
combined with a guess wire `α₀ ∉ J`, and gate 1 likewise produces `α₁ ∉ J`.
If the encoding is at most 58 bits wide then `α₀ = α₁`, which contradicts the
observation table; otherwise all-ones forcing clears `α₀` and contradicts
`not_one_B1_16`.
-/
lemma mixed_regime_card57_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size = 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGguess : (G_guess c).card = 0)
    (hforce : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False :=
by
  classical
  choose g hg using hinv
  have hbit := invert_output_bit obs rs c g hg
  have hobsIn := fun w i => inputWires_obs_bit rs (obs w) (g w) i
  have hguessIn := fun w j => inputWires_guess_bit rs (obs w) (g w) j
  have hsupp_in := fun ι => Program.wireSupport_input c.program ι
  have hsplit := @inputIndex_obs_or_guess (digitWidth rs)

  obtain ⟨hgates, hJm, hJcard⟩ :=
    card57_output_structure c hsize hinj hobsSet hguessCard hmixCard hGguess
  have h0lt : 0 < c.size := by omega
  have h1lt : 1 < c.size := by omega
  obtain ⟨a, ha, hoa, hO₀, hG₀⟩ := hgates ⟨0, h0lt⟩
  obtain ⟨b, hb, hob, hO₁, hG₁⟩ := hgates ⟨1, h1lt⟩
  have hab : a ≠ b := by
    intro h
    subst h
    rw [hoa] at hob
    have := congrArg Fin.val (Wire.gate.inj hob)
    simp at this

  have hgv0 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Wire.gate ⟨0, h0lt⟩) = w.getLsbD a.val := by
    intro w
    rw [← hoa]
    exact hbit w a
  have hgv1 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Wire.gate ⟨1, h1lt⟩) = w.getLsbD b.val := by
    intro w
    rw [← hob]
    exact hbit w b

  have hJw : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, hmo⟩ := hJm j hj
    refine ⟨m, hm4, ?_, ?_, ?_⟩
    · rintro rfl
      rw [hoa] at hmo
      cases hmo
    · rintro rfl
      rw [hob] at hmo
      cases hmo
    · intro w
      rw [← hbit w m, hmo, Program.trace_input, hguessIn]

  have hAnd := obs_and_ne_highBit obs hobs
  obtain ⟨hOne, hTwo⟩ := obs_ne_highBits obs hobs
  have hPair := obs_pair_ne_highBits obs hobs

  obtain ⟨i₀, α₀, hα₀, h0⟩ : ∃ i₀ : Fin 64, ∃ α₀ : Fin (digitWidth rs),
      α₀ ∉ guessInIndices c ∧
      ∀ w : u64, digitBits rs (g w) α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := by
    rcases gf2_gate_cases c.program ⟨0, h0lt⟩ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₀
      rw [hemp] at ht
      simp at ht
    · obtain ⟨ι, rfl⟩ : ∃ ι, v = Wire.input ι := by
        cases v with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hvlt k rfl) (by simp)
      obtain ⟨ι', rfl⟩ : ∃ ι', v' = Wire.input ι' := by
        cases v' with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hv'lt k rfl) (by simp)
      simp only [wireUsesObs, wireUsesGuess, hsupp, hsupp_in] at hO₀ hG₀
      have hval : ∀ w : u64, w.getLsbD a.val =
          (if isXor then (inputWires rs (obs w) (g w) ι ^^ inputWires rs (obs w) (g w) ι')
           else (inputWires rs (obs w) (g w) ι && inputWires rs (obs w) (g w) ι')) := by
        intro w
        rw [← hgv0 w, htr]
        simp only [Program.trace_input]
      have hJa : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
          ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
        intro j hj
        obtain ⟨m, hm4, hma, _, hmw⟩ := hJw j hj
        exact ⟨m, hm4, hma, hmw⟩
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases hsplit ι' with ⟨i', rfl⟩ | ⟨j', rfl⟩
      ·
        exfalso
        obtain ⟨t, ht, hge⟩ := hG₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hge <;> omega
      · exact card57_gate0_extra obs hAnd hTwo (guessInIndices c)
          (fun w j => digitBits rs (g w) j) a ha hJa isXor i j' (fun w => by
            rw [hval w, hobsIn, hguessIn])
      · exact card57_gate0_extra obs hAnd hTwo (guessInIndices c)
          (fun w j => digitBits rs (g w) j) a ha hJa isXor i' j (fun w => by
            rw [hval w, hobsIn, hguessIn]
            cases isXor <;> simp [Bool.xor_comm, Bool.and_comm])
      ·
        exfalso
        obtain ⟨t, ht, hlt⟩ := hO₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hlt

  let V : u64 → Option (Fin 64 ⊕ Fin (digitWidth rs)) → Bool := fun w e =>
    e.elim (w.getLsbD a.val)
      (Sum.elim (fun i => (obs w).getLsbD i.val) (fun j => digitBits rs (g w) j))
  have desc : ∀ v : Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Wire.gate k → k.val < 1) →
      ∃ e : Option (Fin 64 ⊕ Fin (digitWidth rs)),
        (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v = V w e) ∧
        ((∃ t ∈ c.program.wireSupport v, t.val < 64) → e = none ∨ ∃ i, e = some (Sum.inl i)) ∧
        ((∃ t ∈ c.program.wireSupport v, 64 ≤ t.val) → e = none ∨ ∃ j, e = some (Sum.inr j)) := by
    intro v hv
    cases v with
    | gate k =>
      have hk : k = ⟨0, h0lt⟩ := Fin.ext (by have := hv k rfl; simp; omega)
      subst hk
      exact ⟨none, fun w => hgv0 w, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | input ι =>
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨some (Sum.inl i), fun w => ?_, fun _ => Or.inr ⟨i, rfl⟩, fun h => ?_⟩
        · show c.program.trace gf2Interp _ _ = (obs w).getLsbD i.val
          rw [Program.trace_input, hobsIn]
        · exfalso
          obtain ⟨t, ht, hge⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hge
          omega
      · refine ⟨some (Sum.inr j), fun w => ?_, fun h => ?_, fun _ => Or.inr ⟨j, rfl⟩⟩
        · show c.program.trace gf2Interp _ _ = digitBits rs (g w) j
          rw [Program.trace_input, hguessIn]
        · exfalso
          obtain ⟨t, ht, hlt⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hlt
  have hJb : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, _, hmb, hmw⟩ := hJw j hj
    exact ⟨m, hm4, hmb, hmw⟩
  obtain ⟨α₁, hα₁, h1⟩ : ∃ α₁ : Fin (digitWidth rs), α₁ ∉ guessInIndices c ∧
      ((∃ i₁ : Fin 64, ∀ w : u64,
          digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    rcases gf2_gate_cases c.program ⟨1, h1lt⟩ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₁
      rw [hemp] at ht
      simp at ht
    · obtain ⟨d, hd1, hd2, hd3⟩ := desc v hvlt
      obtain ⟨d', hd1', hd2', hd3'⟩ := desc v' hv'lt
      have hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨
          (∃ i, d' = some (Sum.inl i)) := by
        obtain ⟨t, ht, hlt⟩ := hO₁
        rw [hsupp, Finset.mem_union] at ht
        rcases ht with ht | ht
        · rcases hd2 ⟨t, ht, hlt⟩ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hd2' ⟨t, ht, hlt⟩ with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      have hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨
          (∃ j, d' = some (Sum.inr j)) := by
        obtain ⟨t, ht, hge⟩ := hG₁
        rw [hsupp, Finset.mem_union] at ht
        rcases ht with ht | ht
        · rcases hd3 ⟨t, ht, hge⟩ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hd3' ⟨t, ht, hge⟩ with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      have hval : ∀ w : u64, w.getLsbD b.val =
          (if isXor then (V w d ^^ V w d') else (V w d && V w d')) := by
        intro w
        rw [← hgv1 w, htr, hd1, hd1']
      exact card57_gate1_extra obs hAnd hTwo (guessInIndices c)
        (fun w j => digitBits rs (g w) j) a b ha hb hab hJb V (fun _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) isXor d d' hobsUse hguessUse hval

  have hJ8 : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, _, _, hmw⟩ := hJw j hj
    exact ⟨m, hm4, hmw⟩
  have hforce' : digitWidth rs ≤ 58 ∨
      ∀ w : u64, (∀ j ∈ guessInIndices c, digitBits rs (g w) j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs (g w) e = false :=
    hforce.imp id (fun h w => h (g w))
  exact card57_close obs hOne hPair hobs.not_one_B1_16 (guessInIndices c) hJcard
    (fun w j => digitBits rs (g w) j) hJ8 a b ha hb hab i₀ α₀ α₁ hα₀ hα₁ h0 h1 hforce'

theorem card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False :=
by
  classical

  choose g hg using hinv
  have hout := fun k w => invert_output_bit obs rs c g hg w k
  have hobsIn : ∀ (i : Fin (64 + digitWidth rs)), i.val < 64 → ∀ w : u64,
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Wire.input i) =
        (obs w).getLsbD i.val := by
    intro i hi w
    rw [Program.trace_input]
    have hi' : i = Fin.castAdd (digitWidth rs) (⟨i.val, hi⟩ : Fin 64) := Fin.ext rfl
    rw [hi', inputWires_obs_bit]
    rfl
  have hsupIn := fun i => Program.wireSupport_input c.program i

  obtain ⟨rm, hrm⟩ := Finset.card_eq_one.mp hGmix
  obtain ⟨ro, hro⟩ := Finset.card_eq_one.mp hGobs
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hSmix
  have hGg : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
  have h5 : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := by
    have hlow : ∀ k : Fin 64, k ∉ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → 5 ≤ k.val := by decide
    intro k hk
    rw [hobsSet] at hk
    exact hlow k hk
  have hgateGuess : ∀ r : Fin c.size, wireUsesGuess c (Wire.gate r) → r = rm := by
    intro r hr
    by_cases ho : wireUsesObs c (Wire.gate r)
    · have hmem : r ∈ G_mix c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hr⟩
      rw [hrm] at hmem
      exact Finset.mem_singleton.mp hmem
    · have hmem : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hr⟩
      rw [hGg] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  have hgateObs : ∀ r : Fin c.size, wireUsesObs c (Wire.gate r) →
      ¬ wireUsesGuess c (Wire.gate r) → r = ro := by
    intro r ho hng
    have hmem : r ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hng⟩
    rw [hro] at hmem
    exact Finset.mem_singleton.mp hmem

  have hbmem : b ∈ S_mix c := by rw [hb]; exact Finset.mem_singleton_self b
  obtain ⟨hbO, hbG⟩ := (Finset.mem_filter.mp hbmem).2
  have hbout : c.outputs b = Wire.gate rm := by
    cases hob : c.outputs b with
    | input idx =>
      exfalso
      rw [hob] at hbO hbG
      obtain ⟨i, hi, hlt⟩ := hbO
      obtain ⟨i', hi', hge⟩ := hbG
      rw [hsupIn, Finset.mem_singleton] at hi hi'
      subst hi hi'
      omega
    | gate r =>
      rw [hob] at hbG
      rw [hgateGuess r hbG]
  have hb5 : 5 ≤ b.val := h5 b (fun h => (Finset.mem_filter.mp h).2.2 hbG)

  have h4mem : (4 : Fin 64) ∈ S_obs c := by rw [hobsSet]; decide
  have h4val : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Wire.gate ro) = w.getLsbD 4 := by
    obtain ⟨h4O, h4G⟩ := (Finset.mem_filter.mp h4mem).2
    cases ho4 : c.outputs 4 with
    | input idx =>
      exfalso
      rw [ho4] at h4O
      obtain ⟨i, hi, hlt⟩ := h4O
      rw [hsupIn, Finset.mem_singleton] at hi
      subst hi
      obtain ⟨r, hr⟩ := hobs.ne_w4_B0 ⟨i.val, hlt⟩
      apply hr
      have h := hout 4 (BitVec.ofNat 64 r.val)
      rw [ho4, hobsIn i hlt] at h
      exact h
    | gate r =>
      rw [ho4] at h4O h4G
      obtain rfl := hgateObs r h4O h4G
      intro w
      have h := hout 4 w
      rw [ho4] at h
      exact h

  have hcover := S_guess_covers_guess_inputs c hinj hGguess hguessD

  have hclass : ∀ u : Wire (64 + digitWidth rs) c.size,
      (∀ j : Fin c.size, u = Wire.gate j → j.val < rm.val) →
      (¬ wireUsesObs c u ∧ ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
          ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u = w.getLsbD m.val) ∨
      (¬ wireUsesGuess c u ∧ (wireUsesObs c u →
          (∃ i : Fin 64, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u =
              (obs w).getLsbD i.val) ∨
          (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u = w.getLsbD 4))) := by
    intro u hu
    cases u with
    | input idx =>
      by_cases hidx : idx.val < 64
      · right
        refine ⟨?_, fun _ => Or.inl ⟨⟨idx.val, hidx⟩, fun w => hobsIn idx hidx w⟩⟩
        rintro ⟨i, hi, hge⟩
        rw [hsupIn, Finset.mem_singleton] at hi
        subst hi
        omega
      · left
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, hlt⟩
          rw [hsupIn, Finset.mem_singleton] at hi
          subst hi
          omega
        · obtain ⟨m, hmS, hm⟩ := hcover ⟨idx.val - 64, by omega⟩
          have hidx' : Fin.natAdd 64 (⟨idx.val - 64, by omega⟩ : Fin (digitWidth rs)) = idx :=
            Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hidx'] at hm
          refine ⟨m, h5 m ?_, ?_, fun w => ?_⟩
          · intro hmO
            exact (Finset.mem_filter.mp hmS).2.1 (Finset.mem_filter.mp hmO).2.1
          · intro hmb
            rw [hmb, hbout] at hm
            cases hm
          · rw [← hm]; exact hout m w
    | gate j =>
      have hj := hu j rfl
      have hnG : ¬ wireUsesGuess c (Wire.gate j) := by
        intro h
        have := hgateGuess j h
        subst this
        omega
      right
      refine ⟨hnG, fun hO => Or.inr ?_⟩
      obtain rfl := hgateObs j hO hnG
      exact h4val

  have hbit_twoPow : ∀ k : ℕ, (BitVec.twoPow 64 b.val).getLsbD k = decide (b.val = k) := by
    intro k; simp [BitVec.getLsbD_twoPow, b.isLt]
  have hcloseAnd : ∀ m : Fin 64, m ≠ b → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, w.getLsbD b.val = (w.getLsbD m.val && Y w) := by
    intro m hmb Y h
    have hne : b.val ≠ m.val := fun e => hmb (Fin.ext e).symm
    have h' := h (BitVec.twoPow 64 b.val)
    simp only [hbit_twoPow] at h'
    simp [hne] at h'
  have hcloseXor : ∀ m : Fin 64, 5 ≤ m.val → m ≠ b → ∀ Y : u64 → Bool,
      ((∃ i : Fin 64, ∀ w : u64, Y w = (obs w).getLsbD i.val) ∨ (∀ w : u64, Y w = w.getLsbD 4)) →
      ¬ ∀ w : u64, w.getLsbD b.val = (w.getLsbD m.val ^^ Y w) := by
    intro m hm5 hmb Y hY h
    rcases hY with ⟨i, hi⟩ | h4
    · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
      have h' := h (BitVec.ofNat 64 r.val)
      rw [ofNat_getLsbD_false_of_lt_two_pow
            (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) (by omega : 4 ≤ b.val),
          ofNat_getLsbD_false_of_lt_two_pow
            (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) (by omega : 4 ≤ m.val),
          hi, hr] at h'
      simp at h'
    · have hne : b.val ≠ m.val := fun e => hmb (Fin.ext e).symm
      have hne4 : b.val ≠ 4 := by omega
      have h' := h (BitVec.twoPow 64 b.val)
      rw [h4] at h'
      simp only [hbit_twoPow] at h'
      simp [hne, hne4] at h'

  have hfinish : ∀ (u0 u1 : Wire (64 + digitWidth rs) c.size)
      (op : Bool → Bool → Bool), (op = Bool.xor ∨ op = Bool.and) →
      (∀ j : Fin c.size, u0 = Wire.gate j → j.val < rm.val) →
      (∀ j : Fin c.size, u1 = Wire.gate j → j.val < rm.val) →
      (wireUsesObs c u0 ∨ wireUsesObs c u1) → (wireUsesGuess c u0 ∨ wireUsesGuess c u1) →
      (∀ w : u64, w.getLsbD b.val =
        op (c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u0)
          (c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u1)) → False := by
    intro u0 u1 op hop h0 h1 hO hG hrel
    rcases hclass u0 h0 with ⟨hn0, m, hm5, hmb, hm⟩ | ⟨hn0, hy0⟩ <;>
      rcases hclass u1 h1 with ⟨hn1, m', hm5', hmb', hm'⟩ | ⟨hn1, hy1⟩
    · rcases hO with h | h
      · exact hn0 h
      · exact hn1 h
    · have hY := hy1 (hO.resolve_left hn0)
      rcases hop with rfl | rfl
      · exact hcloseXor m hm5 hmb _ hY (fun w => by rw [hrel w, hm w])
      · exact hcloseAnd m hmb _ (fun w => by rw [hrel w, hm w])
    · have hY := hy0 (hO.resolve_right hn1)
      rcases hop with rfl | rfl
      · exact hcloseXor m' hm5' hmb' _ hY (fun w => by rw [hrel w, hm' w, Bool.xor_comm])
      · exact hcloseAnd m' hmb' _ (fun w => by rw [hrel w, hm' w, Bool.and_comm])
    · rcases hG with h | h
      · exact hn0 h
      · exact hn1 h

  have hsplit2 : ∀ (wires : Fin 2 → Wire (64 + digitWidth rs) c.size)
      (Q : Fin (64 + digitWidth rs) → Prop),
      (∃ i ∈ Finset.univ.biUnion (fun k => c.program.wireSupport (wires k)), Q i) →
      (∃ i ∈ c.program.wireSupport (wires 0), Q i) ∨ (∃ i ∈ c.program.wireSupport (wires 1), Q i) := by
    intro wires Q ⟨i, hi, hq⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hi
    fin_cases k
    · exact Or.inl ⟨i, hk, hq⟩
    · exact Or.inr ⟨i, hk, hq⟩
  have hrmMem : rm ∈ G_mix c := by rw [hrm]; exact Finset.mem_singleton_self _
  obtain ⟨hrmO, hrmG⟩ := (Finset.mem_filter.mp hrmMem).2
  have hbV : ∀ w : u64, w.getLsbD b.val =
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Wire.gate rm) := by
    intro w; rw [← hbout]; exact (hout b w).symm
  have hval : ∀ x : Fin (64 + digitWidth rs) → Bool,
      c.program.trace gf2Interp x (Wire.gate rm) =
        gf2Interp (c.program.lines rm).op
          (fun k => c.program.trace gf2Interp x ((c.program.lines rm).wires k)) :=
    fun x => (c.program.lines_eval gf2Interp x rm).symm
  have hsupp : c.program.wireSupport (Wire.gate rm) =
      Finset.univ.biUnion (fun k => c.program.wireSupport ((c.program.lines rm).wires k)) :=
    (c.program.lines_eval _ _ rm).symm
  have hordrm : ∀ j, (∃ k, (c.program.lines rm).wires k = Wire.gate j) →
      j.val < rm.val := fun j ⟨k, hk⟩ => program_wire_gate_lt c.program rm k j hk
  change ∃ i ∈ c.program.wireSupport (Wire.gate rm), i.val < 64 at hrmO
  change ∃ i ∈ c.program.wireSupport (Wire.gate rm), 64 ≤ i.val at hrmG
  rw [hsupp] at hrmO hrmG
  generalize c.program.lines rm = L at hval hrmO hrmG hordrm
  obtain ⟨op, wires⟩ := L
  cases op with
  | const bb =>
    obtain ⟨i, hi, -⟩ := hrmO
    obtain ⟨k, -, -⟩ := Finset.mem_biUnion.mp hi
    exact k.elim0
  | xor =>
    exact hfinish (wires 0) (wires 1) Bool.xor (Or.inl rfl)
      (fun j hj => hordrm j ⟨0, hj⟩) (fun j hj => hordrm j ⟨1, hj⟩)
      (hsplit2 wires _ hrmO) (hsplit2 wires _ hrmG) (fun w => (hbV w).trans (hval _))
  | and =>
    exact hfinish (wires 0) (wires 1) Bool.and (Or.inr rfl)
      (fun j hj => hordrm j ⟨0, hj⟩) (fun j hj => hordrm j ⟨1, hj⟩)
      (hsplit2 wires _ hrmO) (hsplit2 wires _ hrmG) (fun w => (hbV w).trans (hval _))

theorem card58_firstMixedOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hcount : (S_obs c).card + (S_mix c).card = 6)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsum3 : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card ≤ 3)
    (hGguess : (G_guess c).card = 0) (hGmix2 : 2 ≤ (G_mix c).card)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (r₀ : Fin c.size) (hr₀ : r₀ ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r₀ ≤ r)
    (a : Fin 64) (ha : c.outputs a = .gate r₀) : False :=
by
  classical




  have bf4 : ∀ r : ℕ, r < 16 → (BitVec.ofNat 64 (16 + r)).getLsbD 4 = true := by
    intro r hr
    rw [BitVec.getLsbD_ofNat]
    have h := Nat.testBit_two_pow_add_eq r 4
    have h2 : r.testBit 4 = false := Nat.testBit_lt_two_pow (by norm_num; omega)
    rw [h2] at h
    have h3 : (16 + r).testBit 4 = true := by simpa using h
    simp [h3]



  have obs_xor_rel : ∀ (i a m : Fin 64), (4 ≤ a.val ∨ 4 ≤ m.val) →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val) := by

    have hlowhi : ∀ (i l h : Fin 64), l.val < 4 → 4 ≤ h.val →
        ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD l.val ^^ w.getLsbD h.val) := by
      intro i l h hl hh H
      by_cases h4 : h.val = 4
      · obtain ⟨r, hr1, hr2⟩ := hobs.pair_not_imp_w4 l i
        have := H (seed64 r)
        rw [hr2, ← hobs.low_lt4 _ _ hl, h4, hr1] at this
        exact Bool.false_ne_true this
      · obtain ⟨r, hr1, hr2⟩ := hobs.pair_not_imp_hi l i
        have := H (seed64 r)
        rw [hr2, ← hobs.low_lt4 _ _ hl, seed64_getLsbD_hi r h.val (by omega) h.isLt, hr1] at this
        exact Bool.false_ne_true this
    intro i a m hpos H
    by_cases ha : 4 ≤ a.val
    · by_cases hm : 4 ≤ m.val
      ·
        obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
        have := H (BitVec.ofNat 64 r.val)
        rw [hr, ofNat_getLsbD_false_of_lt_two_pow (lt_of_lt_of_le r.isLt (by norm_num)) ha,
          ofNat_getLsbD_false_of_lt_two_pow (lt_of_lt_of_le r.isLt (by norm_num)) hm] at this
        exact Bool.noConfusion this
      · exact hlowhi i m a (by omega) ha (fun w => by rw [H w, Bool.xor_comm])
    · exact hlowhi i a m (by omega) (by omega) H



  have obs_and_rel : ∀ (i j a m : Fin 64), a ≠ m → 4 ≤ a.val → 4 ≤ m.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by

    have h4hi : ∀ (i j h : Fin 64), 5 ≤ h.val →
        ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
          (w.getLsbD 4 ^^ w.getLsbD h.val) := by
      intro i j h hh H
      obtain ⟨r, hr⟩ := hobs.not_one_B0_hi16 i
      have := H (BitVec.ofNat 64 (16 + r.val))
      rw [hr, bf4 r.val r.isLt,
        ofNat_getLsbD_false_of_lt_two_pow (by norm_num; omega) hh] at this
      exact Bool.noConfusion this
    intro i j a m ham ha hm H
    by_cases ha5 : 5 ≤ a.val
    · by_cases hm5 : 5 ≤ m.val
      ·
        obtain ⟨r, hr1, hr2⟩ := hobs.pair_and_not_zero_B0 i j
        have := H (BitVec.ofNat 64 r.val)
        rw [hr1, hr2, ofNat_getLsbD_false_of_lt_two_pow (lt_of_lt_of_le r.isLt (by norm_num)) ha5,
          ofNat_getLsbD_false_of_lt_two_pow (lt_of_lt_of_le r.isLt (by norm_num)) hm5] at this
        exact Bool.noConfusion this
      · have hm4 : m.val = 4 := by omega
        exact h4hi i j a ha5 (fun w => by rw [H w, Bool.xor_comm, hm4])
    · have ha4 : a.val = 4 := by omega
      have hm5 : 5 ≤ m.val := by
        have : a.val ≠ m.val := fun h => ham (Fin.ext h)
        omega
      exact h4hi i j m hm5 (fun w => by rw [H w, ha4])



  have witness_bits : ∀ w : u64, ∃ x : Fin (64 + digitWidth rs) → Bool,
      (∀ k : Fin 64, c.program.trace gf2Interp x (c.outputs k) = w.getLsbD k.val) ∧
      (∀ i : Fin 64, x (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val) := by
    intro w
    obtain ⟨g, hg⟩ := hinv w
    refine ⟨inputWires rs (obs w) g, ?_, ?_⟩
    · intro k
      have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) hg
      simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
      simpa [Circuit.eval, Function.comp_apply] using hbit
    · intro i
      rw [inputWires_castAdd]
      rfl



  have hGg0 : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
  have guess_cover := S_guess_covers_guess_inputs c hinj hGguess hguessD



  have hprev : ∀ k : Fin c.size, k < r₀ → ¬ wireUsesGuess c (Wire.gate k) := by
    intro k hk hg
    by_cases ho : wireUsesObs c (Wire.gate k)
    · have hkm : k ∈ G_mix c := by
        rw [G_mix, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hg⟩
      exact absurd (hmin k hkm) (not_le.mpr hk)
    · have hkg : k ∈ G_guess c := by
        rw [G_guess, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hg⟩
      rw [hGg0] at hkg
      exact Finset.notMem_empty _ hkg
  have hr₀' := (Finset.mem_filter.mp hr₀).2



  have hshape : ∃ (isXor : Bool) (j : Fin (digitWidth rs))
      (Y : Wire (64 + digitWidth rs) c.size),
      ((∃ i : Fin 64, Y = Wire.input (Fin.castAdd (digitWidth rs) i)) ∨
        ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = Wire.gate r') ∧
      ∀ x : Fin (64 + digitWidth rs) → Bool,
        c.program.trace gf2Interp x (Wire.gate r₀) =
          (if isXor then (x (Fin.natAdd 64 j) ^^ c.program.trace gf2Interp x Y)
           else (x (Fin.natAdd 64 j) && c.program.trace gf2Interp x Y)) := by
    rcases gf2_gate_cases c.program r₀ with ⟨hemp, -⟩ |
        ⟨isXor, v, v', hv, hv', hsupp, htr⟩
    · obtain ⟨i, hi, -⟩ := hr₀'.1
      rw [hemp] at hi
      exact absurd hi (Finset.notMem_empty _)

    have key : ∀ (u u' : Wire (64 + digitWidth rs) c.size),
        (∀ k : Fin c.size, u = Wire.gate k → k.val < r₀.val) →
        (∀ k : Fin c.size, u' = Wire.gate k → k.val < r₀.val) →
        c.program.wireSupport (Wire.gate r₀) =
          c.program.wireSupport u ∪ c.program.wireSupport u' →
        (∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Wire.gate r₀) =
            (if isXor then (c.program.trace gf2Interp x u ^^ c.program.trace gf2Interp x u')
             else (c.program.trace gf2Interp x u && c.program.trace gf2Interp x u'))) →
        (∃ idx ∈ c.program.wireSupport u, 64 ≤ idx.val) →
        ∃ (j : Fin (digitWidth rs)) (Y : Wire (64 + digitWidth rs) c.size),
          ((∃ i : Fin 64, Y = Wire.input (Fin.castAdd (digitWidth rs) i)) ∨
            ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = Wire.gate r') ∧
          ∀ x : Fin (64 + digitWidth rs) → Bool,
            c.program.trace gf2Interp x (Wire.gate r₀) =
              (if isXor then (x (Fin.natAdd 64 j) ^^ c.program.trace gf2Interp x Y)
               else (x (Fin.natAdd 64 j) && c.program.trace gf2Interp x Y)) := by
      intro u u' hu hu' hsupp htr ⟨idx, hidx, hge⟩

      have hu_eq : u = Wire.input idx := by
        cases u with
        | input i =>
          rw [Program.wireSupport_input, Finset.mem_singleton] at hidx
          rw [hidx]
        | gate k => exact absurd ⟨idx, hidx, hge⟩ (hprev k (hu k rfl))
      subst hu_eq

      obtain ⟨i₀, hi₀, hlt⟩ := hr₀'.1
      rw [hsupp, Finset.mem_union] at hi₀
      have hi₀' : i₀ ∈ c.program.wireSupport u' := by
        rcases hi₀ with h | h
        · rw [Program.wireSupport_input, Finset.mem_singleton] at h
          rw [h] at hlt
          omega
        · exact h
      have hidxeq : Fin.natAdd 64 (⟨idx.val - 64, by omega⟩ : Fin (digitWidth rs)) = idx :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      refine ⟨⟨idx.val - 64, by omega⟩, u', ?_, fun x => ?_⟩
      · cases u' with
        | input i₁ =>
          left
          rw [Program.wireSupport_input, Finset.mem_singleton] at hi₀'
          subst hi₀'
          exact ⟨⟨i₀.val, hlt⟩, rfl⟩
        | gate k =>
          right
          refine ⟨k, hu' k rfl, ?_, rfl⟩
          rw [G_obs, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨i₀, hi₀', hlt⟩, hprev k (hu' k rfl)⟩
      · rw [htr x, Program.trace_input, hidxeq]
    obtain ⟨idx, hidx, hge⟩ := hr₀'.2
    rw [hsupp, Finset.mem_union] at hidx
    rcases hidx with h | h
    · obtain ⟨j, Y, hY, htrY⟩ := key v v' hv hv' hsupp htr ⟨idx, h, hge⟩
      exact ⟨isXor, j, Y, hY, htrY⟩
    · have htr' : ∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Wire.gate r₀) =
            (if isXor then (c.program.trace gf2Interp x v' ^^ c.program.trace gf2Interp x v)
             else (c.program.trace gf2Interp x v' && c.program.trace gf2Interp x v)) := by
        intro x
        rw [htr x]
        cases isXor
        · exact Bool.and_comm _ _
        · exact Bool.xor_comm _ _
      obtain ⟨j, Y, hY, htrY⟩ :=
        key v' v hv' hv (by rw [hsupp, Finset.union_comm]) htr' ⟨idx, h, hge⟩
      exact ⟨isXor, j, Y, hY, htrY⟩




  obtain ⟨isXor, j, Y, hY, htr⟩ := hshape
  obtain ⟨m, hmS, hm⟩ := guess_cover j

  have haO : a ∉ S_obs c := by
    intro h
    rw [S_obs, Finset.mem_filter, ha] at h
    exact h.2.2 hr₀'.2
  have hmO : m ∉ S_obs c := by
    intro h
    rw [S_obs, Finset.mem_filter] at h
    rw [S_guess, Finset.mem_filter] at hmS
    exact hmS.2.1 h.2.1
  have ham : a ≠ m := by
    intro h
    rw [h, hm] at ha
    cases ha
  have hamv : a.val ≠ m.val := fun h => ham (Fin.ext h)

  have hmain : ∀ w : u64, ∃ x : Fin (64 + digitWidth rs) → Bool,
      (∀ i : Fin 64, x (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val) ∧
      w.getLsbD a.val = (if isXor then (w.getLsbD m.val ^^ c.program.trace gf2Interp x Y)
        else (w.getLsbD m.val && c.program.trace gf2Interp x Y)) := by
    intro w
    obtain ⟨x, hout, hin⟩ := witness_bits w
    refine ⟨x, hin, ?_⟩
    have h1 : x (Fin.natAdd 64 j) = w.getLsbD m.val := by
      rw [← hout m, hm, Program.trace_input]
    rw [← hout a, ha, htr x, h1]

  have hSobs3 : 3 ≤ (S_obs c).card := by omega
  have h4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
  have hmem4 : ∀ k : Fin 64, k.val < 4 → k ∈ ({0, 1, 2, 3} : Finset (Fin 64)) := by
    decide
  cases isXor with
  | false =>

    obtain ⟨x, -, h⟩ := hmain (BitVec.twoPow 64 a.val)
    simp [a.isLt] at h
    exact hamv h.1.symm
  | true =>
    rcases hY with ⟨i, rfl⟩ | ⟨r', hr'lt, hr'O, rfl⟩
    ·
      have hpos : 4 ≤ a.val ∨ 4 ≤ m.val := by
        by_contra hcon
        push Not at hcon
        have hsub : insert a (insert m (S_obs c)) ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hmem4 _ (by omega)
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hmem4 _ (by omega)
          exact hobsSub hk
        have haM : a ∉ insert m (S_obs c) := by
          rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem haM, Finset.card_insert_of_notMem hmO, h4] at hcard
        omega
      apply obs_xor_rel i a m hpos
      intro w
      obtain ⟨x, hin, h⟩ := hmain w
      simp only [↓reduceIte, Program.trace_input, hin] at h
      rw [h, Bool.xor_comm (w.getLsbD m.val), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    ·
      have hGo1 : 1 ≤ (G_obs c).card := Finset.card_pos.mpr ⟨r', hr'O⟩
      have hGo : (G_obs c).card = 1 := by omega
      have hGc : (G_const c).card = 0 := by omega
      have hSeq : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) :=
        Finset.eq_of_subset_of_card_le hobsSub (by omega)
      have hlow : ∀ k : Fin 64, k ∉ S_obs c → 4 ≤ k.val := by
        intro k hk
        by_contra hlt
        apply hk
        rw [hSeq]
        exact hmem4 k (by omega)
      have ha4 := hlow a haO
      have hm4 := hlow m hmO
      have hGc0 : G_const c = ∅ := Finset.card_eq_zero.mp hGc

      have hbot : ∀ k : Fin c.size, ¬ k < r' := by
        intro k hk
        have hng := hprev k (lt_trans hk hr'lt)
        have ho : wireUsesObs c (Wire.gate k) := by
          by_contra ho
          have hkc : k ∈ G_const c := by
            rw [G_const, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hng⟩
          rw [hGc0] at hkc
          exact Finset.notMem_empty _ hkc
        have hkO : k ∈ G_obs c := by
          rw [G_obs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hng⟩
        have hkr : k = r' := Finset.card_le_one.mp (le_of_eq hGo) k hkO r' hr'O
        rw [hkr] at hk
        exact lt_irrefl _ hk

      have hr'' := (Finset.mem_filter.mp hr'O).2
      have hobsGate : ∃ (isXor : Bool) (p q : Fin 64), ∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Wire.gate r') =
            (if isXor then (x (Fin.castAdd (digitWidth rs) p) ^^ x (Fin.castAdd (digitWidth rs) q))
             else (x (Fin.castAdd (digitWidth rs) p) && x (Fin.castAdd (digitWidth rs) q))) := by
        rcases gf2_gate_cases c.program r' with ⟨hemp, -⟩ |
            ⟨isXor, v, v', hv, hv', hsupp, htr⟩
        · obtain ⟨i, hi, -⟩ := hr''.1
          rw [hemp] at hi
          exact absurd hi (Finset.notMem_empty _)

        have hin : ∀ u : Wire (64 + digitWidth rs) c.size,
            (∀ k : Fin c.size, u = Wire.gate k → k.val < r'.val) →
            c.program.wireSupport u ⊆ c.program.wireSupport (Wire.gate r') →
            ∃ p : Fin 64, ∀ x : Fin (64 + digitWidth rs) → Bool,
              c.program.trace gf2Interp x u = x (Fin.castAdd (digitWidth rs) p) := by
          intro u hu hsub
          cases u with
          | gate k => exact absurd (hu k rfl) (hbot k)
          | input idx =>
            have hidx : idx.val < 64 := by
              by_contra hge
              push Not at hge
              apply hr''.2
              refine ⟨idx, hsub ?_, hge⟩
              rw [Program.wireSupport_input]
              exact Finset.mem_singleton_self _
            refine ⟨⟨idx.val, hidx⟩, fun x => ?_⟩
            rw [Program.trace_input]
            rfl
        obtain ⟨p, hp⟩ := hin v hv (by rw [hsupp]; exact Finset.subset_union_left)
        obtain ⟨q, hq⟩ := hin v' hv' (by rw [hsupp]; exact Finset.subset_union_right)
        exact ⟨isXor, p, q, fun x => by rw [htr x, hp x, hq x]⟩
      obtain ⟨isXor', p, q, htr'⟩ := hobsGate
      cases isXor' with
      | true =>
        apply obs_pair_ne_highBits obs hobs p q a m ha4 hm4 ham
        intro w
        obtain ⟨x, hin, h⟩ := hmain w
        simp only [↓reduceIte, htr' x, hin] at h
        rw [h, Bool.xor_comm (w.getLsbD m.val), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      | false =>
        apply obs_and_rel p q a m ham ha4 hm4
        intro w
        obtain ⟨x, hin, h⟩ := hmain w
        simp only [↓reduceIte, Bool.false_eq_true, htr' x, hin] at h
        rw [h, Bool.xor_comm (w.getLsbD m.val), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem card58_oneGuessGate_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False :=
by
  classical

  choose g hg using hinv
  have hbit := invert_output_bit obs rs c g hg
  have hobsIn := fun w i => inputWires_obs_bit rs (obs w) (g w) i
  have hguessIn := fun w j => inputWires_guess_bit rs (obs w) (g w) j
  have hsupp_in := fun ι => Program.wireSupport_input c.program ι
  have hsplit := @inputIndex_obs_or_guess (digitWidth rs)

  have hU_out : ∀ (k : Fin 64) (j : Fin (digitWidth rs)),
      c.outputs k = Wire.input (Fin.natAdd 64 j) →
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD k.val := by
    intro k j hk w
    rw [← hbit w k, hk, Program.trace_input, hguessIn]

  have hGc : G_const c = ∅ := Finset.card_eq_zero.mp hGconst
  have hGo : G_obs c = ∅ := Finset.card_eq_zero.mp hGobs
  obtain ⟨γ, hγeq⟩ := Finset.card_eq_one.mp hGguess
  have hγmem : γ ∈ G_guess c := by rw [hγeq]; exact Finset.mem_singleton_self γ
  have hγO : ¬ wireUsesObs c (Wire.gate γ) := (Finset.mem_filter.mp hγmem).2.1
  have hγG : wireUsesGuess c (Wire.gate γ) := (Finset.mem_filter.mp hγmem).2.2
  have hnoObs : ∀ r : Fin c.size, ¬ wireUsesObs c (Wire.gate r) → r = γ := by
    intro r hO
    by_cases hG : wireUsesGuess c (Wire.gate r)
    · have hr : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
      rw [hγeq] at hr
      exact Finset.mem_singleton.mp hr
    · have hr : r ∈ G_const c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
      rw [hGc] at hr
      exact absurd hr (Finset.notMem_empty r)
  have hObsMix : ∀ r : Fin c.size, wireUsesObs c (Wire.gate r) → r ∈ G_mix c := by
    intro r hO
    by_cases hG : wireUsesGuess c (Wire.gate r)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
    · have hr : r ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
      rw [hGo] at hr
      exact absurd hr (Finset.notMem_empty r)

  obtain ⟨isXor, p, q, hγval⟩ : ∃ (isXor : Bool) (p q : Fin (digitWidth rs)), ∀ w : u64,
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Wire.gate γ) =
        (if isXor then (digitBits rs (g w) p ^^ digitBits rs (g w) q)
         else (digitBits rs (g w) p && digitBits rs (g w) q)) := by
    rcases gf2_gate_cases c.program γ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hγG
      rw [hemp] at ht
      simp at ht
    · have arg : ∀ t : Wire (64 + digitWidth rs) c.size,
          (∀ k : Fin c.size, t = Wire.gate k → k.val < γ.val) →
          c.program.wireSupport t ⊆ c.program.wireSupport (Wire.gate γ) →
          ∃ j : Fin (digitWidth rs), t = Wire.input (Fin.natAdd 64 j) := by
        intro t htlt hsub
        cases t with
        | gate k =>
          exfalso
          have hk : k ≠ γ := by
            intro h
            have := htlt k rfl
            rw [h] at this
            omega
          have hkO : wireUsesObs c (Wire.gate k) := by
            by_contra hn
            exact hk (hnoObs k hn)
          obtain ⟨i, hi, hlt⟩ := hkO
          exact hγO ⟨i, hsub hi, hlt⟩
        | input ι =>
          rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exfalso
            apply hγO
            refine ⟨Fin.castAdd (digitWidth rs) i, hsub ?_, ?_⟩
            · rw [hsupp_in]
              exact Finset.mem_singleton_self _
            · simp
          · exact ⟨j, rfl⟩
      obtain ⟨p, rfl⟩ := arg v hvlt (by rw [hsupp]; exact Finset.subset_union_left)
      obtain ⟨q, rfl⟩ := arg v' hv'lt (by rw [hsupp]; exact Finset.subset_union_right)
      refine ⟨isXor, p, q, fun w => ?_⟩
      rw [htr]
      simp only [Program.trace_input, hguessIn]

  have hι : Function.Injective (fun j : Fin (digitWidth rs) =>
      (Wire.input (Fin.natAdd 64 j) :
        Wire (64 + digitWidth rs) c.size)) := by
    intro j j' h
    have h' := congrArg Fin.val (Wire.input.inj h)
    simp only [Fin.val_natAdd] at h'
    exact Fin.ext (by omega)
  have hcov : ∀ T : Finset (Fin 64),
      (∀ k ∈ T, ∃ j : Fin (digitWidth rs),
        c.outputs k = Wire.input (Fin.natAdd 64 j)) →
      T.card ≤ (Finset.univ.filter (fun j : Fin (digitWidth rs) =>
        ∃ k ∈ T, c.outputs k = Wire.input (Fin.natAdd 64 j))).card := by
    intro T hT
    calc T.card = (T.image c.outputs).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.univ.filter (fun j : Fin (digitWidth rs) =>
            ∃ k ∈ T, c.outputs k = Wire.input (Fin.natAdd 64 j))).image
            (fun j : Fin (digitWidth rs) =>
              (Wire.input (Fin.natAdd 64 j) :
                Wire (64 + digitWidth rs) c.size))).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, hj⟩ := hT k hk
          exact Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hj⟩, hj.symm⟩
      _ = _ := Finset.card_image_of_injective _ hι

  have hSg' : ∀ k ∈ S_guess c,
      (∃ j : Fin (digitWidth rs), c.outputs k = Wire.input (Fin.natAdd 64 j)) ∨
        c.outputs k = Wire.gate γ := by
    intro k hk
    obtain ⟨hkO, hkG⟩ := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | gate r =>
      right
      rw [hok] at hkO
      rw [hnoObs r hkO]
    | input ι =>
      left
      rw [hok] at hkO
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exfalso
        apply hkO
        refine ⟨Fin.castAdd (digitWidth rs) i, ?_, ?_⟩
        · rw [hsupp_in]
          exact Finset.mem_singleton_self _
        · simp
      · exact ⟨j, rfl⟩

  have hZ : ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
      (∀ j : Fin (digitWidth rs), digitBits rs (g w) j = false) ∧
      c.program.trace gf2Interp (inputWires rs (obs w) (g w))
        (Wire.gate γ) = false := by
    intro w hw
    by_cases hγout : ∃ k₀, c.outputs k₀ = Wire.gate γ
    ·
      obtain ⟨k₀, hk₀⟩ := hγout
      have hk₀S : k₀ ∈ S_guess c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hk₀]
        exact ⟨hγO, hγG⟩
      have hγw : ∀ x : u64, c.program.trace gf2Interp (inputWires rs (obs x) (g x))
          (Wire.gate γ) = x.getLsbD k₀.val := by
        intro x
        rw [← hk₀]
        exact hbit x k₀
      have hTin : ∀ k ∈ (S_guess c).erase k₀, ∃ j : Fin (digitWidth rs),
          c.outputs k = Wire.input (Fin.natAdd 64 j) := by
        intro k hk
        obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
        rcases hSg' k hkS with h | h
        · exact h
        · exact absurd (hinj (h.trans hk₀.symm)) hne
      have hTcard : ((S_guess c).erase k₀).card + 1 = digitWidth rs := by
        rw [Finset.card_erase_of_mem hk₀S]
        have := Finset.card_pos.mpr ⟨k₀, hk₀S⟩
        omega
      have hle := hcov _ hTin
      obtain ⟨Cov, hCov⟩ : ∃ Cov : Finset (Fin (digitWidth rs)),
          Cov = Finset.univ.filter (fun j : Fin (digitWidth rs) =>
            ∃ k ∈ (S_guess c).erase k₀,
              c.outputs k = Wire.input (Fin.natAdd 64 j)) := ⟨_, rfl⟩
      rw [← hCov] at hle
      have hunc : (Finset.univ \ Cov).card ≤ 1 := by
        rw [Finset.card_univ_sdiff, Fintype.card_fin]
        omega
      have hC : ∀ j ∈ Cov, ∃ m ∈ S_guess c, m ≠ k₀ ∧
          ∀ x : u64, digitBits rs (g x) j = x.getLsbD m.val := by
        intro j hj
        rw [hCov] at hj
        obtain ⟨m, hmT, hm⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨hne, hmS⟩ := Finset.mem_erase.mp hmT
        exact ⟨m, hmS, hne, hU_out m j hm⟩
      have hCw : ∀ j ∈ Cov, digitBits rs (g w) j = false := by
        intro j hj
        obtain ⟨m, hmS, -, hm⟩ := hC j hj
        rw [hm w]
        exact hw m hmS
      have hek₀ : (BitVec.twoPow 64 k₀.val).getLsbD k₀.val = true := by
        simp
      have hCe : ∀ j ∈ Cov, digitBits rs (g (BitVec.twoPow 64 k₀.val)) j = false := by
        intro j hj
        obtain ⟨m, -, hne, hm⟩ := hC j hj
        rw [hm, BitVec.getLsbD_twoPow]
        have : k₀.val ≠ m.val := fun h => hne (Fin.ext h).symm
        simp [this]
      have hwk₀ : w.getLsbD k₀.val = false := hw k₀ hk₀S
      refine ⟨fun j => ?_, by rw [hγw w]; exact hwk₀⟩
      by_cases hj : j ∈ Cov
      · exact hCw j hj
      · have hall : ∀ j', j' ≠ j → j' ∈ Cov := by
          intro j' hne
          by_contra hj'
          exact hne (Finset.card_le_one.mp hunc j'
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj'⟩) j
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩))
        have hide := hγval (BitVec.twoPow 64 k₀.val)
        have hidw := hγval w
        rw [hγw, hek₀] at hide
        rw [hγw, hwk₀] at hidw
        by_cases hp : p = j <;> by_cases hq : q = j
        · rw [hp, hq] at hide hidw
          cases isXor
          · simpa using hidw.symm
          · simp at hide
        · rw [hp, hCe q (hall q hq)] at hide
          rw [hp, hCw q (hall q hq)] at hidw
          cases isXor
          · simp at hide
          · simpa using hidw.symm
        · rw [hq, hCe p (hall p hp)] at hide
          rw [hq, hCw p (hall p hp)] at hidw
          cases isXor
          · simp at hide
          · simpa using hidw.symm
        · rw [hCe p (hall p hp), hCe q (hall q hq)] at hide
          cases isXor <;> simp at hide
    ·
      push Not at hγout
      have hSin : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
          c.outputs k = Wire.input (Fin.natAdd 64 j) := by
        intro k hk
        rcases hSg' k hk with h | h
        · exact h
        · exact absurd h (hγout k)
      have hle := hcov _ hSin
      obtain ⟨Cov, hCov⟩ : ∃ Cov : Finset (Fin (digitWidth rs)),
          Cov = Finset.univ.filter (fun j : Fin (digitWidth rs) =>
            ∃ k ∈ S_guess c, c.outputs k = Wire.input (Fin.natAdd 64 j)) :=
        ⟨_, rfl⟩
      rw [← hCov, hguessD] at hle
      have huniv : Cov = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := Finset.card_le_univ Cov
        rw [Fintype.card_fin] at this ⊢
        omega
      have hall : ∀ j, digitBits rs (g w) j = false := by
        intro j
        have hj : j ∈ Cov := by rw [huniv]; exact Finset.mem_univ j
        rw [hCov] at hj
        obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.mp hj).2
        rw [hU_out k j hkj w]
        exact hw k hk
      refine ⟨hall, ?_⟩
      rw [hγval w, hall p, hall q]
      cases isXor <;> rfl

  have hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀, hmin⟩ : ∃ r₀ ∈ G_mix c, ∀ r ∈ G_mix c, r₀ ≤ r :=
    ⟨(G_mix c).min' hne, Finset.min'_mem _ hne, fun r hr => Finset.min'_le _ r hr⟩
  obtain ⟨a, ha⟩ := hhit r₀ hr₀
  have hr₀O : wireUsesObs c (Wire.gate r₀) := (Finset.mem_filter.mp hr₀).2.1
  have hr₀G : wireUsesGuess c (Wire.gate r₀) := (Finset.mem_filter.mp hr₀).2.2
  have h4 : ∀ k : Fin 64, k ∉ S_obs c → 4 ≤ k.val := by
    intro k hk
    rw [hobsSet] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk
    simp at hk
    omega
  have haObs : a ∉ S_obs c := by
    intro h
    have h' := (Finset.mem_filter.mp h).2.2
    rw [ha] at h'
    exact h' hr₀G
  have haG : a ∉ S_guess c := by
    intro h
    have h' := (Finset.mem_filter.mp h).2.1
    rw [ha] at h'
    exact h' hr₀O
  have ha4 : 4 ≤ a.val := h4 a haObs
  have hk4 : ∀ k ∈ S_guess c, 4 ≤ k.val := fun k hk =>
    h4 k (fun h => (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp h).2.1)
  have hka : ∀ k ∈ S_guess c, k ≠ a := fun k hk h => haG (h ▸ hk)
  have hva : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Wire.gate r₀) = w.getLsbD a.val := by
    intro w
    rw [← ha]
    exact hbit w a
  rcases gf2_gate_cases c.program r₀ with
    ⟨hemp, _⟩ | ⟨isXor', v, v', hvlt, hv'lt, hsupp, htr⟩
  · obtain ⟨t, ht, _⟩ := hr₀O
    rw [hemp] at ht
    simp at ht
  ·
    have desc : ∀ t : Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, t = Wire.gate k → k.val < r₀.val) →
        (∃ i : Fin 64, t = Wire.input (Fin.castAdd (digitWidth rs) i)) ∨
        ((¬ ∃ i ∈ c.program.wireSupport t, i.val < 64) ∧
          ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
            c.program.trace gf2Interp (inputWires rs (obs w) (g w)) t = false) := by
      intro t ht
      cases t with
      | gate k =>
        right
        have hk : k = γ := by
          apply hnoObs
          intro hO
          have h1 : r₀.val ≤ k.val := hmin k (hObsMix k hO)
          have h2 := ht k rfl
          omega
        rw [hk]
        exact ⟨hγO, fun w hw => (hZ w hw).2⟩
      | input ι =>
        rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · right
          refine ⟨?_, fun w hw => ?_⟩
          · rintro ⟨i, hi, hlt⟩
            rw [hsupp_in, Finset.mem_singleton] at hi
            subst hi
            simp at hlt
          · rw [Program.trace_input, hguessIn]
            exact (hZ w hw).1 j
    have hobsIn' : ∀ (i : Fin 64) (w : u64),
        c.program.trace gf2Interp (inputWires rs (obs w) (g w))
          (Wire.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val := by
      intro i w
      rw [Program.trace_input, hobsIn]
    have hnoG : ∀ i : Fin 64, ¬ ∃ t ∈ c.program.wireSupport
        (Wire.input (Fin.castAdd (digitWidth rs) i)), 64 ≤ t.val := by
      rintro i ⟨t, ht, hge⟩
      rw [hsupp_in, Finset.mem_singleton] at ht
      subst ht
      simp at hge
      omega

    have key : ∀ (i : Fin 64) (Y : u64 → Bool),
        (∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) → Y w = false) →
        (∀ w : u64, w.getLsbD a.val =
          (if isXor' then ((obs w).getLsbD i.val ^^ Y w)
           else ((obs w).getLsbD i.val && Y w))) → False := by
      intro i Y hY hval
      cases isXor'
      · have hZa : ∀ k ∈ S_guess c, (BitVec.twoPow 64 a.val).getLsbD k.val = false := by
          intro k hk
          rw [BitVec.getLsbD_twoPow]
          have : a.val ≠ k.val := fun h => hka k hk (Fin.ext h).symm
          simp [this]
        have h := hval (BitVec.twoPow 64 a.val)
        rw [hY _ hZa] at h
        simp at h
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
        have h := hval (BitVec.ofNat 64 r.val)
        rw [hY _ (fun k hk => ofNat_getLsbD_false_of_lt_two_pow
              (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) (hk4 k hk)),
          ofNat_getLsbD_false_of_lt_two_pow
            (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) ha4, hr] at h
        simp at h
    rcases desc v hvlt with ⟨i, rfl⟩ | ⟨hvO, hvZ⟩ <;>
      rcases desc v' hv'lt with ⟨i', rfl⟩ | ⟨hv'O, hv'Z⟩
    ·
      obtain ⟨t, ht, hge⟩ := hr₀G
      rw [hsupp, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact hnoG i ⟨t, ht, hge⟩
      · exact hnoG i' ⟨t, ht, hge⟩
    · exact key i (fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v') hv'Z
        (fun w => by rw [← hva w, htr, hobsIn'])
    · exact key i' (fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v) hvZ
        (fun w => by
          rw [← hva w, htr, hobsIn']
          cases isXor' <;> simp [Bool.xor_comm, Bool.and_comm])
    ·
      obtain ⟨t, ht, hlt⟩ := hr₀O
      rw [hsupp, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact hvO ⟨t, ht, hlt⟩
      · exact hv'O ⟨t, ht, hlt⟩

theorem card58_secondGateOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGguess : (G_guess c).card = 0)
    (r₀ r₁ : Fin c.size) (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1)
    (hr₀mix : r₀ ∈ G_mix c) (hr₁mix : r₁ ∈ G_mix c)
    (a : Fin 64) (ha : c.outputs a = .gate r₁) : False :=
by
  classical

  choose g hg using hinv
  have hbit := invert_output_bit obs rs c g hg
  have hobsIn := fun w i => inputWires_obs_bit rs (obs w) (g w) i
  have hguessIn := fun w j => inputWires_guess_bit rs (obs w) (g w) j
  have hsupp_in := fun ι => Program.wireSupport_input c.program ι
  have hsplit := @inputIndex_obs_or_guess (digitWidth rs)

  have hhigh : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val := by
    intro k hk
    by_contra hlt
    have hmem : k ∈ S_obs c := by
      rw [hobsSet]
      have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
    exact (Finset.mem_filter.mp hmem).2.2 hk
  obtain ⟨hO₀, hG₀⟩ := (Finset.mem_filter.mp hr₀mix).2
  obtain ⟨hO₁, hG₁⟩ := (Finset.mem_filter.mp hr₁mix).2
  have ha4 : 4 ≤ a.val := hhigh a (by rw [ha]; exact hG₁)

  have hgv1 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Wire.gate r₁) = w.getLsbD a.val := by
    intro w
    rw [← ha]
    exact hbit w a

  have hcov := S_guess_covers_guess_inputs c hinj hGguess hguessD

  have hU : ∀ j : Fin (digitWidth rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j
    obtain ⟨m, hm, hmo⟩ := hcov j
    refine ⟨m, hhigh m (Finset.mem_filter.mp hm).2.2, ?_, ?_⟩
    · rintro rfl
      rw [ha] at hmo
      cases hmo
    · intro w
      rw [← hbit w m, hmo, Program.trace_input, hguessIn]

  have htw : ∀ k : Fin 64, (BitVec.twoPow 64 a.val).getLsbD k.val = decide (a.val = k.val) := by
    intro k
    simp [eq_comm]
  have htwa : (BitVec.twoPow 64 a.val).getLsbD a.val = true := by
    rw [htw a]; simp
  have hUtw : ∀ j : Fin (digitWidth rs),
      digitBits rs (g (BitVec.twoPow 64 a.val)) j = false := by
    intro j
    obtain ⟨m, _, hma, hm⟩ := hU j
    rw [hm, htw m, decide_eq_false_iff_not]
    exact fun h => hma (Fin.ext h.symm)
  have hUb0 : ∀ (j : Fin (digitWidth rs)) (r : Fin 16),
      digitBits rs (g (BitVec.ofNat 64 r.val)) j = false := by
    intro j r
    obtain ⟨m, hm4, _, hm⟩ := hU j
    rw [hm]
    exact ofNat_getLsbD_false_of_lt_two_pow
      (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) hm4

  have hAnd := obs_and_ne_highBit obs hobs
  have hPair := obs_pair_ne_highBits obs hobs

  obtain ⟨isXor₀, i₀, j₀, hg0⟩ : ∃ (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin (digitWidth rs)),
      ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
          (Wire.gate r₀) =
        (if isXor₀ then ((obs w).getLsbD i₀.val ^^ digitBits rs (g w) j₀)
         else ((obs w).getLsbD i₀.val && digitBits rs (g w) j₀)) := by
    rcases gf2_gate_cases c.program r₀ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₀
      rw [hemp] at ht
      simp at ht
    · obtain ⟨ι, rfl⟩ : ∃ ι, v = Wire.input ι := by
        cases v with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hvlt k rfl) (by omega)
      obtain ⟨ι', rfl⟩ : ∃ ι', v' = Wire.input ι' := by
        cases v' with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hv'lt k rfl) (by omega)
      simp only [wireUsesObs, wireUsesGuess, hsupp, hsupp_in] at hO₀ hG₀
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases hsplit ι' with ⟨i', rfl⟩ | ⟨j', rfl⟩
      ·
        exfalso
        obtain ⟨t, ht, hge⟩ := hG₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hge <;> omega
      · exact ⟨isXor, i, j', fun w => by
          rw [htr]
          simp only [Program.trace_input, hobsIn, hguessIn]⟩
      · exact ⟨isXor, i', j, fun w => by
          rw [htr]
          simp only [Program.trace_input, hobsIn, hguessIn]
          cases isXor <;> simp [Bool.xor_comm, Bool.and_comm]⟩
      ·
        exfalso
        obtain ⟨t, ht, hlt⟩ := hO₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hlt

  let V : u64 → Option (Fin 64 ⊕ Fin (digitWidth rs)) → Bool := fun w e =>
    e.elim (c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Wire.gate r₀))
      (Sum.elim (fun i => (obs w).getLsbD i.val) (fun j => digitBits rs (g w) j))
  have hVo : ∀ (w : u64) (i : Fin 64), V w (some (Sum.inl i)) = (obs w).getLsbD i.val :=
    fun _ _ => rfl
  have hVg : ∀ (w : u64) (j : Fin (digitWidth rs)),
      V w (some (Sum.inr j)) = digitBits rs (g w) j := fun _ _ => rfl

  have hGtw : V (BitVec.twoPow 64 a.val) none =
      (isXor₀ && (obs (BitVec.twoPow 64 a.val)).getLsbD i₀.val) := by
    show c.program.trace gf2Interp _ _ = _
    rw [hg0, hUtw]
    cases isXor₀ <;> simp
  have hGb0 : ∀ r : Fin 16, V (BitVec.ofNat 64 r.val) none =
      (isXor₀ && (obs (BitVec.ofNat 64 r.val)).getLsbD i₀.val) := by
    intro r
    show c.program.trace gf2Interp _ _ = _
    rw [hg0, hUb0]
    cases isXor₀ <;> simp
  have desc : ∀ v : Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Wire.gate k → k.val < r₁.val) →
      ∃ e : Option (Fin 64 ⊕ Fin (digitWidth rs)),
        (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v = V w e) ∧
        ((∃ t ∈ c.program.wireSupport v, t.val < 64) → e = none ∨ ∃ i, e = some (Sum.inl i)) ∧
        ((∃ t ∈ c.program.wireSupport v, 64 ≤ t.val) → e = none ∨ ∃ j, e = some (Sum.inr j)) := by
    intro v hv
    cases v with
    | gate k =>
      have hk : k = r₀ := Fin.ext (by have := hv k rfl; omega)
      rw [hk]
      exact ⟨none, fun w => rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | input ι =>
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨some (Sum.inl i), fun w => ?_, fun _ => Or.inr ⟨i, rfl⟩, fun h => ?_⟩
        · show c.program.trace gf2Interp _ _ = (obs w).getLsbD i.val
          rw [Program.trace_input, hobsIn]
        · exfalso
          obtain ⟨t, ht, hge⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hge
          omega
      · refine ⟨some (Sum.inr j), fun w => ?_, fun h => ?_, fun _ => Or.inr ⟨j, rfl⟩⟩
        · show c.program.trace gf2Interp _ _ = digitBits rs (g w) j
          rw [Program.trace_input, hguessIn]
        · exfalso
          obtain ⟨t, ht, hlt⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hlt
  rcases gf2_gate_cases c.program r₁ with
    ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
  · obtain ⟨t, ht, _⟩ := hO₁
    rw [hemp] at ht
    simp at ht
  obtain ⟨d, hd1, hd2, hd3⟩ := desc v hvlt
  obtain ⟨d', hd1', hd2', hd3'⟩ := desc v' hv'lt
  have hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨
      (∃ i, d' = some (Sum.inl i)) := by
    obtain ⟨t, ht, hlt⟩ := hO₁
    rw [hsupp, Finset.mem_union] at ht
    rcases ht with ht | ht
    · rcases hd2 ⟨t, ht, hlt⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases hd2' ⟨t, ht, hlt⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨
      (∃ j, d' = some (Sum.inr j)) := by
    obtain ⟨t, ht, hge⟩ := hG₁
    rw [hsupp, Finset.mem_union] at ht
    rcases ht with ht | ht
    · rcases hd3 ⟨t, ht, hge⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases hd3' ⟨t, ht, hge⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have hval : ∀ w : u64, w.getLsbD a.val =
      (if isXor then (V w d ^^ V w d') else (V w d && V w d')) := by
    intro w
    rw [← hgv1 w, htr, hd1, hd1']

  have hval_swap : ∀ w : u64, w.getLsbD a.val =
      (if isXor then (V w d' ^^ V w d) else (V w d' && V w d)) :=
    fun w => (hval w).trans (bool_bin_comm isXor (V w d) (V w d'))
  cases isXor
  ·
    have hv : ∀ w : u64, w.getLsbD a.val = (V w d && V w d') :=
      fun w => by rw [hval w]; rfl
    have hand_none_none (h : ∀ w : u64, w.getLsbD a.val = (V w none && V w none)) : False := by
      cases isXor₀
      · have h' := h (BitVec.twoPow 64 a.val)
        rw [hGtw, htwa] at h'
        simp at h'
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i₀
        have h' := h (BitVec.ofNat 64 r.val)
        rw [hGb0, ofNat_getLsbD_false_of_lt_two_pow
          (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) ha4, hr] at h'
        simp at h'
    have hand_none_obs (i' : Fin 64)
        (h : ∀ w : u64, w.getLsbD a.val = (V w none && (obs w).getLsbD i'.val)) : False :=
      hAnd i' a ha4 (fun w => V w none) (fun w => by
        rw [Bool.and_comm]; exact (h w).symm)
    have hand_guess (j : Fin (digitWidth rs)) (Y : u64 → Bool)
        (h : ∀ w : u64, w.getLsbD a.val = (digitBits rs (g w) j && Y w)) : False := by
      have h' := h (BitVec.twoPow 64 a.val)
      rw [hUtw, htwa] at h'
      simp at h'
    rcases d with _ | (i | j)
    · rcases d' with _ | (i' | j')
      · exact hand_none_none hv
      · exact hand_none_obs i' (fun w => by simpa [hVo] using hv w)
      · exact hand_guess j' (fun w => V w none) (fun w => by
          simpa [hVg, Bool.and_comm] using hv w)
    · exact hAnd i a ha4 (fun w => V w d') (fun w => (hv w).symm)
    · exact hand_guess j (fun w => V w d') (fun w => by simpa [hVg] using hv w)
  ·
    have hv : ∀ w : u64, w.getLsbD a.val = (V w d ^^ V w d') :=
      fun w => by rw [hval w]; rfl
    have hv_swap : ∀ w : u64, w.getLsbD a.val = (V w d' ^^ V w d) :=
      fun w => by rw [hval_swap w]; rfl

    have hpairCase : ∀ i' : Fin 64, isXor₀ = true →
        (∀ w : u64, w.getLsbD a.val = (V w none ^^ (obs w).getLsbD i'.val)) → False := by
      intro i' hx hw
      obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
      apply hPair i₀ i' a m₀ ha4 hm₀4 (Ne.symm hm₀a)
      intro w
      have h := hw w
      have hg : V w none = ((obs w).getLsbD i₀.val ^^ w.getLsbD m₀.val) := by
        show c.program.trace gf2Interp _ _ = _
        simp only [hg0, hx, hm₀, ↓reduceIte]
      rw [hg] at h
      rw [h]
      cases (obs w).getLsbD i₀.val <;> cases (obs w).getLsbD i'.val <;>
        cases w.getLsbD m₀.val <;> rfl
    have hxor_none_obs (i' : Fin 64)
        (h : ∀ w : u64, w.getLsbD a.val = (V w none ^^ (obs w).getLsbD i'.val)) : False := by
      cases isXor₀
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i'
        have h' := h (BitVec.ofNat 64 r.val)
        rw [hGb0, ofNat_getLsbD_false_of_lt_two_pow
            (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) ha4, hr] at h'
        simp at h'
      · exact hpairCase i' rfl h
    have hxor_none_guess (j' : Fin (digitWidth rs))
        (h : ∀ w : u64, w.getLsbD a.val = (V w none ^^ digitBits rs (g w) j')) : False := by
      cases isXor₀
      · have h' := h (BitVec.twoPow 64 a.val)
        rw [hGtw, hUtw, htwa] at h'
        simp at h'
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i₀
        have h' := h (BitVec.ofNat 64 r.val)
        rw [hGb0, hUb0, ofNat_getLsbD_false_of_lt_two_pow
            (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) ha4, hr] at h'
        simp at h'
    have hxor_obs_guess (i : Fin 64) (j' : Fin (digitWidth rs))
        (h : ∀ w : u64, w.getLsbD a.val =
          ((obs w).getLsbD i.val ^^ digitBits rs (g w) j')) : False := by
      obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
      have h' := h (BitVec.ofNat 64 r.val)
      rw [hUb0, ofNat_getLsbD_false_of_lt_two_pow
            (lt_of_lt_of_le r.isLt (by norm_num : 16 ≤ 2 ^ 4)) ha4, hr] at h'
      simp at h'
    rcases d with _ | (i | j)
    · rcases d' with _ | (i' | j')
      · have h := hv (BitVec.twoPow 64 a.val)
        rw [Bool.xor_self, htwa] at h
        simp at h
      · exact hxor_none_obs i' (fun w => by simpa [hVo] using hv w)
      · exact hxor_none_guess j' (fun w => by simpa [hVg] using hv w)
    · rcases d' with _ | (i' | j')
      · exact hxor_none_obs i (fun w => by simpa [hVo] using hv_swap w)
      · simp at hguessUse
      · exact hxor_obs_guess i j' (fun w => by simpa [hVo, hVg] using hv w)
    · rcases d' with _ | (i' | j')
      · exact hxor_none_guess j (fun w => by simpa [hVg] using hv_swap w)
      · exact hxor_obs_guess i' j (fun w => by
          simpa [hVo, hVg, Bool.xor_comm] using hv w)
      · simp at hobsUse

/--
Subregime A has one mixed gate computing an observation or `w_4` combined with a
guess bit; both `and` and `xor` fail on `twoPow b` or on `B0[:16]`. Subregime B
splits on whether there is a guess-only gate: if not, either the earliest mixed
gate is an output, or it is unused and gate 1 is an output; if there is one
guess-only gate, both mixed gates are outputs.
-/
lemma mixed_regime_card58_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hw : digitWidth rs = 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hguess : (S_guess c).card = 58)
    (hreg :
      (S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
      (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card)) :
    False :=
by
  have hsum := gate_classes_card c
  have hcount64 := output_classes_card c hnonconst
  have hguessD : (S_guess c).card = digitWidth rs := by rw [hguess, hw]
  have hcount : (S_obs c).card + (S_mix c).card = 6 := by omega
  have hmixle := S_mix_card_le c hinj
  rcases hreg with ⟨hobsSet, -, hGobs, hGguess, hGmix, hSmix⟩ | ⟨hobsSub, hGmix2⟩
  · exact card58_regimeA_impossible obs hobs rs c hinv hinj hguessD hobsSet hGobs hGguess
      hGmix hSmix
  · have h4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
    have hobs4 : (S_obs c).card ≤ 4 := by
      have := Finset.card_le_card hobsSub
      omega

    have hobsEq : (S_obs c).card = 4 → S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) := by
      intro h
      exact Finset.eq_of_subset_of_card_le hobsSub (by omega)
    by_cases hG : (G_guess c).card = 0
    · have hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)
      have hr₀ : (G_mix c).min' hne ∈ G_mix c := Finset.min'_mem _ _
      have hmin : ∀ r ∈ G_mix c, (G_mix c).min' hne ≤ r := fun r hr => Finset.min'_le _ r hr
      by_cases hout0 : ∃ a, c.outputs a = .gate ((G_mix c).min' hne)
      ·
        obtain ⟨a, ha⟩ := hout0
        exact card58_firstMixedOutput_impossible obs hobs rs c hinv hinj hguessD hcount hobsSub
          (by omega) hG hGmix2 hmixle _ hr₀ hmin a ha
      ·
        push Not at hout0
        have h1 := S_mix_card_add_unused_le c hinj {(G_mix c).min' hne}
          (by simpa using hr₀) (by simpa using hout0)
        rw [Finset.card_singleton] at h1
        have hGmix3 : (G_mix c).card = 3 := by omega
        have hsize3 : c.size = 3 := by omega
        have hobsSet := hobsEq (by omega)
        have huniv : G_mix c = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
        have hr₀val : ((G_mix c).min' hne).val = 0 := by
          have hle := hmin ⟨0, by omega⟩ (by rw [huniv]; exact Finset.mem_univ _)
          have hle' : ((G_mix c).min' hne).val ≤ 0 := hle
          omega
        have hz1 : (⟨1, by omega⟩ : Fin c.size) ∈ G_mix c := by
          rw [huniv]; exact Finset.mem_univ _
        have hz1out : ∃ a, c.outputs a = .gate (⟨1, by omega⟩ : Fin c.size) := by
          by_contra hno
          push Not at hno
          have hne01 : (G_mix c).min' hne ≠ (⟨1, by omega⟩ : Fin c.size) := by
            intro h
            have := congrArg Fin.val h
            simp only at this
            omega
          have h2 := S_mix_card_add_unused_le c hinj
            {(G_mix c).min' hne, (⟨1, by omega⟩ : Fin c.size)}
            (by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact hr₀
              · rw [Finset.mem_singleton.mp hr]; exact hz1)
            (by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact hout0
              · rw [Finset.mem_singleton.mp hr]; exact hno)
          rw [Finset.card_pair hne01] at h2
          omega
        obtain ⟨a, ha⟩ := hz1out
        exact card58_secondGateOutput_impossible obs hobs rs c hinv hinj hguessD hobsSet hG
          _ _ hr₀val rfl hr₀ hz1 a ha
    ·
      have hGg1 : (G_guess c).card = 1 := by omega
      have hGm2 : (G_mix c).card = 2 := by omega
      have hGc0 : (G_const c).card = 0 := by omega
      have hGo0 : (G_obs c).card = 0 := by omega
      have hSobs4 : (S_obs c).card = 4 := by omega
      have hobsSet := hobsEq hSobs4
      have hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r := by
        intro r hr
        by_contra hno
        push Not at hno
        have h1 := S_mix_card_add_unused_le c hinj {r} (by simpa using hr) (by simpa using hno)
        rw [Finset.card_singleton] at h1
        omega
      exact card58_oneGuessGate_impossible obs hobs rs c hinv hinj hguessD hobsSet hGc0 hGo0
        hGg1 hGm2 hhit

public theorem example_1_0 :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) := by
  rintro ⟨N, hNle, R, hdec⟩
  have hufast : ConcreteUFast u64 3 N 64 R.reconstruct :=
    circuitDecoder_bitVec_iff.mp hdec
  have hgf2 : Gf2Fast u64 3 N 64 R.reconstruct :=
    concreteUFast_gf2Fast hufast
  dsimp [Gf2Fast] at hgf2
  obtain ⟨rs, hrs, c, hsize, heval⟩ := hgf2
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 0) rs c := by
    intro w
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by
      ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps (decorationObs 1 0) := decorationSeed_empirical_props
  obtain ⟨hinj, hnonconst, hcap, hsplit⟩ :=
    obsOnly_gate_bounds (decorationObs 1 0) hobs rs hprod_le c hsize hinv
  rcases hsplit with ⟨hcard58, hreg⟩ | ⟨hobsSet, hguessCard, hmixCard, hGmix, _, _, hGguess⟩
  · have hrs58 : rs.prod = 2 ^ 58 := by
      rw [hcard58] at hcap
      omega
    have hw58 := digitWidth_of_prod_eq_two_pow rs 58 hrs58
    exact mixed_regime_card58_impossible (decorationObs 1 0) hobs rs hw58
      c hsize hinv hinj hnonconst hcard58 hreg
  · have hsize3 : c.size = 3 := by
      have hle_univ : (G_mix c).card ≤ (Finset.univ : Finset (Fin c.size)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [hGmix, Finset.card_univ, Fintype.card_fin] at hle_univ
      omega
    have hSguess_input := S_guess_is_guess_input c (Finset.card_eq_zero.mp hGguess)
    have hJcard : (guessInIndices c).card = 57 := by
      rw [← hguessCard]
      symm
      refine Finset.card_bij
        (fun k hk => (hSguess_input k hk).choose) ?_ ?_ ?_
      · intro k hk
        rw [guessInIndices, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, k, (hSguess_input k hk).choose_spec⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (hSguess_input k₁ hk₁).choose_spec
        have h2 := (hSguess_input k₂ hk₂).choose_spec
        apply hinj
        rw [h1, h2, heq]
      · intro j hj
        rw [guessInIndices, Finset.mem_filter] at hj
        obtain ⟨_, k, hk⟩ := hj
        have hkS : k ∈ S_guess c := by
          rw [S_guess, Finset.mem_filter]
          refine ⟨Finset.mem_univ k, ?_, ?_⟩
          · rintro ⟨i, hi, hlt⟩
            rw [hk, Program.wireSupport_input, Finset.mem_singleton] at hi
            subst hi
            simp [Fin.natAdd] at hlt
          · refine ⟨Fin.natAdd 64 j, ?_, ?_⟩
            · rw [hk, Program.wireSupport_input, Finset.mem_singleton]
            · simp [Fin.natAdd]
        refine ⟨k, hkS, ?_⟩
        have hspec := (hSguess_input k hkS).choose_spec
        have heq := hk.symm.trans hspec
        have hval := congrArg Fin.val (Wire.input.inj heq)
        simp [Fin.natAdd] at hval
        exact Fin.ext hval.symm
    have hforce := digitBits_allOnes_forcing rs 57 (guessInIndices c)
      (by simpa using hprod_le) hJcard
    exact mixed_regime_card57_impossible (decorationObs 1 0) hobs rs c
      hsize3 hinv hinj hobsSet hguessCard hmixCard hGguess hforce
