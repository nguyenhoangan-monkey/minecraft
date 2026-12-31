module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Decoration.CircuitSynth
public import Minecraft.Decoration.Example_1_0
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
open Cslib.Circuits

public structure EvenParityObsProps (obs : u64 → u64) : Prop
    extends HighBitObsProps obs 5 3 1 where
  low_lt5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  highBits_zero_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = false
  highBits_one_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 2 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = true
  lowBit_zero_highBits_zero_obs_true : ∀ (b₀ i : Fin 64) (S : Finset (Fin 64)),
    b₀.val < 5 → 5 ≤ i.val → S.card ≤ 4 → (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      w.getLsbD b₀.val = false ∧ (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = true
  lowBit_one_hiObs_false : ∀ (b₀ m i : Fin 64), b₀.val < 5 → 5 ≤ m.val → 5 ≤ i.val → ∃ w : u64,
    w.getLsbD b₀.val = true ∧ w.getLsbD m.val = false ∧ (obs w).getLsbD i.val = false
  lowBit_one_highAll_one_hiObs_false : ∀ (b₀ i : Fin 64), b₀.val < 5 → 5 ≤ i.val → ∃ w : u64,
    w.getLsbD b₀.val = true ∧ (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false
  highBits_zero_obs_and : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧
        (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  hiBit_obs_eq : ∀ (b : Bool) (k i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val = b ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val
  hiBit_ne_obs_and_zero : ∀ (c : Bool) (k l i : Fin 64), 5 ≤ k.val → ∃ w : u64,
    ((obs w).getLsbD l.val ^^ c) ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = false
  hiBit_ne_obs_and_obs_eq : ∀ (k l i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val
  hiBit_ne_obs_xor_and_zero : ∀ (k l p i : Fin 64), 5 ≤ k.val → l ≠ p → ∃ w : u64,
    ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
      (obs w).getLsbD i.val = false
  highBits_zero_obs_true_false : ∀ (S : Finset (Fin 64)) (l i : Fin 64), S.card ≤ 2 →
    (∀ p ∈ S, 5 ≤ p.val) → l ≠ i → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧
        (obs w).getLsbD l.val = true ∧ (obs w).getLsbD i.val = false
  highBits_ne_obs_false : ∀ (a m l : Fin 64), 5 ≤ a.val → 5 ≤ m.val → a ≠ m → ∃ w : u64,
    w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false
  highAll_one_obs_zero_zero : ∀ (i j : Fin 64), ∃ w : u64,
    (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false ∧ (obs w).getLsbD j.val = false
  highAll_one_obs_true : ∀ (i : Fin 64), ∃ w : u64,
    (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = true
  tripleAffine_ne_highBit : ∀ (k i₀ i₁ i₂ : Fin 64) (c : Bool), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠
      ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^ (obs w).getLsbD i₂.val ^^ c)
  quadAffine_ne_highBit : ∀ (k i₀ i₁ i₂ i₃ : Fin 64) (c : Bool), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠
      ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^
        (obs w).getLsbD i₂.val ^^ (obs w).getLsbD i₃.val ^^ c)
  tripleXor_ne_xor_highBits : ∀ (a m i₀ i₁ i₂ : Fin 64), 5 ≤ a.val → 5 ≤ m.val →
    i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ → ∃ w : u64,
      (w.getLsbD a.val ^^ w.getLsbD m.val) ≠
        ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^ (obs w).getLsbD i₂.val)

lemma decorationObs11_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs 1 1 w).getLsbD j = w.getLsbD j := by
  have h32 : (16 * 1 + 16 * 1 : u64).getLsbD j = false :=
    (by decide : ∀ k : Fin 5, (16 * 1 + 16 * 1 : u64).getLsbD k.val = false) ⟨j, hj⟩
  rw [decorationObs_getLsbD_low 1 1 w j hj, h32, Bool.xor_false]

lemma seed64_getLsbD_lo (r : Fin 64) (hr : r.val < 32) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = r.val.testBit k := by
  simp only [seed64, hr, ↓reduceIte, BitVec.getLsbD_ofNat, show k < 64 by omega,
    decide_true, Bool.true_and]

lemma seed64_getLsbD_lo_hi (r : Fin 64) (hr : 32 ≤ r.val) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = !(r.val - 32).testBit k := by
  simp only [seed64, show ¬ r.val < 32 by omega, ↓reduceIte, BitVec.getLsbD_xor,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, show k < 64 by omega, decide_true,
    Bool.true_and, Bool.true_xor]

def obsTable : Vector u64 64 := #v[
  0xa7b093feab808800#64, 0x85f052765e32b1c1#64, 0xff4313730d9dcc62#64, 0x736ccb7d7e8c6843#64,
  0x2e6a36b6793d3444#64, 0x091f2922fdff7f85#64, 0xdc7e808089bf2326#64, 0x4374c503d90300e7#64,
  0x36b962794f64c488#64, 0xbe946b917436a709#64, 0xa0437bb400f8106a#64, 0x01e793f8011880ab#64,
  0xc911bc4a6b27370c#64, 0xc56dd6371458f08d#64, 0x5e8c79d871d5c9ce#64, 0x0e407956f71fad4f#64,
  0x59de1881162451f0#64, 0xc8f0f26a1f03fe71#64, 0xfa640f7194df72f2#64, 0xca11a811d11d6f53#64,
  0x424e9d2193efe074#64, 0x3f8008200984dcd5#64, 0xf2964b94f96d1096#64, 0x6a848e6b4a16eb97#64,
  0x75865ae21d468258#64, 0x5a866b6fe41f3099#64, 0x86d80a8b1ca8de5a#64, 0x06b295b2357f131b#64,
  0xd789af144512dfbc#64, 0x9899503d364de9bd#64, 0x8a379409942efade#64, 0xfe791cea328539bf#64,
  0x047c8f328c29847f#64, 0x7c9a31040fd6ef9e#64, 0xc2d175876a55ff3d#64, 0x9b481da7e8f78e1c#64,
  0x465cff9cecc7b0bb#64, 0x05abec49f791e7da#64, 0x4f805b8075a0e3d9#64, 0xb991f682c5371918#64,
  0x6f5e0941f1ba3337#64, 0x8a7a0566e34fb376#64, 0xaa49a43528f8e055#64, 0x483efee328fcce74#64,
  0x27bd9e28200d5993#64, 0x4d64ec363ca0df32#64, 0x5c8c3796a6f2c871#64, 0xc02643747a280a70#64,
  0x748a3353a0d8be8f#64, 0x1d14c2dd2a858b2e#64, 0x4329c50e47b906cd#64, 0x5d3120b7d592cacc#64,
  0x41e9c91fa9007fab#64, 0x2c5e65e3a8a51cca#64, 0xef242f8fe5b3db49#64, 0xda0f97327e675988#64,
  0x9e80149f0cc32287#64, 0xc938f0824f0c84a6#64, 0xe959d6ac40814c05#64, 0x2eb31e808e0f8404#64,
  0x06ab6ce64afa1c23#64, 0xa62bc97d417672e2#64, 0xa97ffd06835b10e1#64, 0xaeb59e2ee1f8a540#64
]

lemma obsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 0 (by decide) r)) =
      obsTable[obsBatchIdx 0 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 16 (by decide) r)) =
      obsTable[obsBatchIdx 16 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 32 (by decide) r)) =
      obsTable[obsBatchIdx 32 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 48 (by decide) r)) =
      obsTable[obsBatchIdx 48 (by decide) r] := by
  decide +kernel

lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 1 (seed64 r) = obsTable[r] :=
  seed64_table_eq _ _ obsTable_eq_00_16 obsTable_eq_16_32 obsTable_eq_32_48 obsTable_eq_48_64

def neSeeds : Vector u64 48 := #v[
  0x0000000000000000#64, 0x5692161d100b05e5#64, 0xdbd238973a2b148a#64, 0x1e535eede31428f0#64,
  0xb7a4712c74562914#64, 0xb6bf613dbebb45dc#64, 0xd17707977078336c#64, 0x12ae30237b17df14#64,
  0xd56b1fbb9ceba9e8#64, 0x826c6abf7fdd5ad7#64, 0x075c8519a9320579#64, 0x3462d848f53abb6d#64,
  0x37be58e8d7213bbc#64, 0xdcfa9555b5f881d1#64, 0x255c6046f62fbe29#64, 0x0392754934ea1539#64,
  0xd9844bcecca4a8bd#64, 0x302b8631721c51be#64, 0xffcb5c99f6aa8871#64, 0xe34a1ed09841f857#64,
  0x0eb90a3352640af2#64, 0xd633b1846faf2b49#64, 0xfd95fa4db404dd7b#64, 0x378a5760be593ca5#64,
  0xd59eef30db86cab8#64, 0xd7a982c106d3fe38#64, 0xe8a33702fa0a06db#64, 0x32469675332a0efc#64,
  0xdf890a4933721ba2#64, 0x4f7abb7627b74f52#64, 0x0724ea9269d42a72#64, 0x540f172e046ef165#64,
  0xadfb1ebb497fad45#64, 0xb4941eef820868c7#64, 0xc67949c3a864283c#64, 0x43e7cefc06c022be#64,
  0xff96b931ed5510e2#64, 0x499ef488ef760e18#64, 0x5b64875d6615936e#64, 0x271c93c147c4cd83#64,
  0xb74fd707f0b39325#64, 0x66d1ecf1bbb89d25#64, 0xa759ea27d4727622#64, 0x4f0a61d9c798d8ca#64,
  0xfb2bf4996809baf7#64, 0xbdbfb556329aee83#64, 0x6f14aec17cb2794b#64, 0x5a9ff51ba33adc1c#64
]

def neTable : Vector u64 48 := #v[
  0xa7b093feab808800#64, 0x5f4c8dbafa07d0a5#64, 0xa3cb43223497b90a#64, 0x203b92eca06dbcd0#64,
  0x847b51b2a20d0254#64, 0xef3b438fda4192bc#64, 0xdee8b27cec47604c#64, 0x00b603ac9f095d54#64,
  0xc92d022223f5f8e8#64, 0x7bb1092dd5945557#64, 0x1cf66875a0000579#64, 0xd200214a544f168d#64,
  0xb1fafc8a82a982fc#64, 0xcc7879c2ef5e1391#64, 0x02a5ee99534f1e29#64, 0xccd2860b10fa0c19#64,
  0x43b29112531e555d#64, 0x4c2abdc953571c3e#64, 0xb683fe3b0b499af1#64, 0x919dc67d830e4d17#64,
  0x427b63056237ad12#64, 0x7d9261b26686a949#64, 0xb4efaa378cc7e77b#64, 0x1d56e550c5e4c8e5#64,
  0x51612c164f961378#64, 0xa9e83c7d3b3f66b8#64, 0x41cc72ceb58a347b#64, 0xe4ff2a13726d47fc#64,
  0x22122469c8525d22#64, 0x559f3cdb7613a972#64, 0x6c256ae5bc427852#64, 0x903f0cba86334d05#64,
  0xe9bb0ff6a7ae2385#64, 0x04cff07bbeb8a587#64, 0x787b7e6e7c22093c#64, 0x7e29a9bdb92c635e#64,
  0x146e41733316e402#64, 0x35e0398331cebfb8#64, 0x6919074c62f3aa0e#64, 0x8ba7df4fb63c8763#64,
  0x6bca866dacf94565#64, 0x9d4532adf9dea065#64, 0x12c910e8a4730222#64, 0xe770849af762430a#64,
  0xde68a582192713d7#64, 0xa48da6a6dd501603#64, 0x53f0d264f31f768b#64, 0x7ae97739304f417c#64
]

def neBatchIdx (base : ℕ) (hbase : base + 16 ≤ 48) (r : Fin 16) : Fin 48 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma neTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 0 (by decide) r] =
      neTable[neBatchIdx 0 (by decide) r] := by
  decide +kernel

lemma neTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 16 (by decide) r] =
      neTable[neBatchIdx 16 (by decide) r] := by
  decide +kernel

lemma neTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 32 (by decide) r] =
      neTable[neBatchIdx 32 (by decide) r] := by
  decide +kernel

lemma neTable_eq : ∀ r : Fin 48, decorationObs 1 1 neSeeds[r] = neTable[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = neBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [neBatchIdx])
    rw [hr]; exact neTable_eq_00_16 ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = neBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [neBatchIdx]; omega)
      rw [hr]; exact neTable_eq_16_32 ⟨r.val - 16, by omega⟩
    · have hr : r = neBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
        Fin.ext (by simp [neBatchIdx]; omega)
      rw [hr]; exact neTable_eq_32_48 ⟨r.val - 32, by omega⟩

def obsHiMask : u64 := 0xffffffffffffffe0#64

lemma obsHiMask_getLsbD : ∀ i : Fin 64, obsHiMask.getLsbD i.val = decide (5 ≤ i.val) := by
  decide +kernel

def obsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => x) &&
  (List.finRange 5).all (fun b₀ =>
    ((orMaskAux tbl (fun r _ => decide (r.val < 32) && !r.val.testBit b₀.val) (fun x => x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 32) && r.val.testBit b₀.val) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (32 ≤ r.val) && !(r.val - 32).testBit b₀.val) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask)) &&
  (List.finRange 64).all (fun l =>
    obsCovers tbl (fun r x => decide (32 ≤ r.val) && !x.getLsbD l.val) (fun x => ~~~x) &&
    obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => if x.getLsbD l.val then x else ~~~x) &&
    obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => if x.getLsbD l.val then x else ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r.val)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => !(x.getLsbD l.val ^^ decide (32 ≤ r.val))) (fun x => ~~~x) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 32))
      (fun x => if x.getLsbD l.val then ~~~x else x) 64 ||| BitVec.twoPow 64 l.val) ==
      BitVec.allOnes 64) &&
    ((orMaskAux tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val)
      (fun x => ~~~x) 64 ||| BitVec.twoPow 64 l.val) == BitVec.allOnes 64) &&
    obsCovers tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val) (fun x => x))

/-- Row `x` keeps the bits that agree with `x_i`, so a set bit `j` marks `x_i = x_j`. -/
def orMaskPairRows (rows : List u64) (i : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun x => if x.getLsbD i.val then x else ~~~x) rows acc

lemma orMaskPairRows_sound (rows : List u64) (i : Fin 64) (acc : u64)
    (h : orMaskPairRows rows i acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨
      ∃ x ∈ rows, x.getLsbD i.val = x.getLsbD j.val := by
  rcases orMaskRows_sound _ rows acc h j with hacc | ⟨x, hx, hcur⟩
  · exact Or.inl hacc
  · refine Or.inr ⟨x, hx, ?_⟩
    cases hi : x.getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_not, j.isLt,
        decide_true, Bool.true_and, Bool.not_eq_true'] at hcur
      exact hcur.symm
    · simp only [hi, ↓reduceIte] at hcur
      exact hcur.symm

def checkNeObsEq (tbl : Vector u64 64) : Bool :=
  (List.finRange 64).all fun l =>
    let rows := ((List.finRange 64).filter fun r =>
      tbl[r].getLsbD l.val ^^ decide (32 ≤ r.val)).map fun r => tbl[r]
    (List.finRange 64).all fun i => orMaskPairRows rows i 0#64

lemma checkNeObsEq_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkNeObsEq tbl = true) :
    ∀ (k l i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
      (obs w).getLsbD l.val ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val := by
  intro k l i j hk
  simp only [checkNeObsEq, List.all_eq_true, List.mem_finRange, forall_const] at hchk
  rcases orMaskPairRows_sound _ i 0#64 (hchk l i) j with h0 | ⟨x, hx, hij⟩
  · simp at h0
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hne := (List.mem_filter.mp hr).2
    refine ⟨seed64 r, ?_, by rw [heq r]; exact hij⟩
    rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
    exact (by decide : ∀ a b : Bool, (a ^^ b) = true → a ≠ b) _ _ hne

/-- Row `(b, x)` contributes `¬x` only when `x_l ⊕ x_p ≠ b`, so a set bit `i` marks a row with
`x_l ⊕ x_p ≠ b` and `x_i = 0`. -/
def orMaskXorZero (rows : List (Bool × u64)) (l p : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun q => if (q.2.getLsbD l.val ^^ q.2.getLsbD p.val) ^^ q.1 then ~~~q.2 else 0#64)
    rows acc

lemma orMaskXorZero_sound (rows : List (Bool × u64)) (l p : Fin 64) (acc : u64)
    (h : orMaskXorZero rows l p acc = true) (i : Fin 64) :
    acc.getLsbD i.val = true ∨
      ∃ q ∈ rows, (q.2.getLsbD l.val ^^ q.2.getLsbD p.val) ≠ q.1 ∧ q.2.getLsbD i.val = false := by
  rcases orMaskRows_sound _ rows acc h i with hacc | ⟨⟨b, x⟩, hq, hcur⟩
  · exact Or.inl hacc
  · dsimp only at hcur
    split_ifs at hcur with hcond
    · exact Or.inr ⟨(b, x), hq, (by decide : ∀ a b : Bool, (a ^^ b) = true → a ≠ b) _ _ hcond,
        by simpa [BitVec.getLsbD_not, i.isLt] using hcur⟩
    · simp at hcur

def checkXorZero (tbl : Vector u64 64) : Bool :=
  let rows := (List.finRange 64).map fun r => (decide (32 ≤ r.val), tbl[r])
  (List.finRange 64).all fun l =>
    (List.finRange 64).all fun p =>
      if p.val ≤ l.val then true
      else orMaskXorZero rows l p 0#64

lemma checkXorZero_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkXorZero tbl = true) :
    ∀ (k l p i : Fin 64), 5 ≤ k.val → l ≠ p → ∃ w : u64,
      ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
        (obs w).getLsbD i.val = false := by
  have hlt : ∀ (k l p i : Fin 64), 5 ≤ k.val → l.val < p.val → ∃ w : u64,
      ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
        (obs w).getLsbD i.val = false := by
    intro k l p i hk hlp
    simp only [checkXorZero, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have hlp' := hchk l p
    simp only [show ¬ p.val ≤ l.val by omega, ↓reduceIte] at hlp'
    rcases orMaskXorZero_sound _ l p 0#64 hlp' i with h0 | ⟨q, hq, hne, hi0⟩
    · simp at h0
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hi0⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
      exact hne
  intro k l p i hk hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hlt k l p i hk h
  · obtain ⟨w, hw, hi0⟩ := hlt k p l i hk h
    exact ⟨w, by rwa [Bool.xor_comm], hi0⟩

/-- Row `(s, o)` contributes `¬o` only when the seed bits `s_a` and `s_m` differ, so a set bit
`l` marks a seed with `s_a ≠ s_m` whose observation has `o_l = 0`. -/
def orMaskNeRows (rows : List (u64 × u64)) (a m : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun q => if q.1.getLsbD a.val ^^ q.1.getLsbD m.val then ~~~q.2 else 0#64) rows acc

lemma orMaskNeRows_sound (rows : List (u64 × u64)) (a m : Fin 64) (acc : u64)
    (h : orMaskNeRows rows a m acc = true) (l : Fin 64) :
    acc.getLsbD l.val = true ∨
      ∃ p ∈ rows, p.1.getLsbD a.val ≠ p.1.getLsbD m.val ∧ p.2.getLsbD l.val = false := by
  rcases orMaskRows_sound _ rows acc h l with hacc | ⟨⟨s, o⟩, hp, hcur⟩
  · exact Or.inl hacc
  · dsimp only at hcur
    split_ifs at hcur with hcond
    · exact Or.inr ⟨(s, o), hp, (by decide : ∀ x y : Bool, (x ^^ y) = true → x ≠ y) _ _ hcond,
        by simpa [BitVec.getLsbD_not, l.isLt] using hcur⟩
    · simp at hcur

def checkNeTable (seeds tbl : Vector u64 48) : Bool :=
  let rows := (List.finRange 48).map fun r => (seeds[r], tbl[r])
  (List.finRange 64).all fun a =>
    if a.val < 5 then true
    else (List.finRange 64).all fun m =>
      if m.val ≤ a.val then true
      else orMaskNeRows rows a m 0#64

lemma checkNeTable_sound {obs : u64 → u64} {seeds tbl : Vector u64 48}
    (heq : ∀ r : Fin 48, obs seeds[r] = tbl[r])
    (hchk : checkNeTable seeds tbl = true) :
    ∀ (a m l : Fin 64), 5 ≤ a.val → 5 ≤ m.val → a ≠ m → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
  have hlt : ∀ (a m l : Fin 64), 5 ≤ a.val → a.val < m.val → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
    intro a m l ha ham
    simp only [checkNeTable, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have ha' := hchk a
    simp only [show ¬ a.val < 5 by omega, ↓reduceIte, List.all_eq_true, List.mem_finRange,
      forall_const] at ha'
    have ham' := ha' m
    simp only [show ¬ m.val ≤ a.val by omega, ↓reduceIte] at ham'
    rcases orMaskNeRows_sound _ a m 0#64 ham' l with h0 | ⟨p, hp, hne, hl0⟩
    · simp at h0
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨seeds[r], hne, by rw [heq r]; exact hl0⟩
  intro a m l ha hm hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hlt a m l ha h
  · obtain ⟨w, hw, hl0⟩ := hlt m a l hm h
    exact ⟨w, hw.symm, hl0⟩

@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

namespace ObsAffine

def obsBit (i : Fin 64) : ObsAffine := ⟨BitVec.twoPow 64 i.val, false, false⟩

instance : XorOp ObsAffine := ⟨fun a b => ⟨a.mask ^^^ b.mask, a.c1 ^^ b.c1, a.chi ^^ b.chi⟩⟩

def evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool :=
  gf2InnerProduct f.mask (row r) ^^ f.c1 ^^ (f.chi && decide (32 ≤ r.val))

def maskWeight (f : ObsAffine) : ℕ :=
  (Finset.univ.filter (fun i : Fin 64 => f.mask.getLsbD i.val = true)).card

instance : Zero ObsAffine := ⟨⟨0#64, false, false⟩⟩

lemma maskWeight_obsBit (i : Fin 64) : (obsBit i).maskWeight ≤ 1 := by
  have hsub : Finset.univ.filter (fun t : Fin 64 =>
      (BitVec.twoPow 64 i.val).getLsbD t.val = true) ⊆ {i} := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      twoPow_getLsbD, decide_eq_true_eq] at ht ⊢
    exact ht
  exact (Finset.card_le_card hsub).trans (by simp)

lemma maskWeight_xor_le (a b : ObsAffine) :
    (a ^^^ b).maskWeight ≤ a.maskWeight + b.maskWeight := by
  have hsub : Finset.univ.filter (fun t : Fin 64 => (a.mask ^^^ b.mask).getLsbD t.val = true) ⊆
      Finset.univ.filter (fun t : Fin 64 => a.mask.getLsbD t.val = true) ∪
      Finset.univ.filter (fun t : Fin 64 => b.mask.getLsbD t.val = true) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      BitVec.getLsbD_xor] at ht ⊢
    exact (by decide : ∀ x y : Bool, (x ^^ y) = true → x = true ∨ y = true) _ _ ht
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end ObsAffine

def dualRows : Vector u64 64 := #v[
  0xba52f6a28a82a2a8#64, 0xef602b6b412691f0#64, 0xd3df82cb98ca8530#64, 0x7b7a1590293ff150#64,
  0x174c4f98e955fb79#64, 0x4049e743876b188c#64, 0xce82eb7e62947ae6#64, 0xe03cdd22ba9808d3#64,
  0x9c39c030a3479a71#64, 0xba2f16a631180685#64, 0x57d29982df8f2363#64, 0x8e66277318101a21#64,
  0x1619bc32511c61cb#64, 0x469729814df8d6c1#64, 0x1900e525507db034#64, 0x772b61fff9ecc55f#64,
  0xc4c10c14fab8ecda#64, 0x4b6c678f06a3837f#64, 0xd7624c22531386b8#64, 0x2c8b72b8317a8c8e#64,
  0x75bee269aaff69ce#64, 0x56a83c9aac909e1c#64, 0x695c44fde5ee6609#64, 0x65f890fcf84f8d76#64,
  0x1d7edc95ef6f7551#64, 0x4860f5b21d78c3fa#64, 0xb5934bca19bc2a94#64, 0xb97c140f10b3afdc#64,
  0xd2a75fc1ca151be2#64, 0x7822c9b0e40bc4e0#64, 0x323bae3c0a9810f0#64, 0x6a6c21dd4f1cc436#64,
  0xaea71b72d9e039f9#64, 0x2ce3215333c5d367#64, 0x47ab549142facfd0#64, 0xe7dbb3c93f61d11c#64,
  0xe2c268b9d44d658c#64, 0x9d6d5341c9f9f1e0#64, 0xd52ba30bd7d60299#64, 0x5d1bb42cc37c4517#64,
  0xe92161a37208a570#64, 0x336eaf092893f805#64, 0xc664da5086e1beff#64, 0xb33d07a4560cd89d#64,
  0x40323f7914d01d50#64, 0x077ca57f72fdc6c2#64, 0x870476b3662d592a#64, 0x95ac5803458b5b4a#64,
  0x6fe3780bd4867b27#64, 0x11a063f389c7c2c5#64, 0xb4d59f43561c35c2#64, 0x8b39719bf4053f8f#64,
  0xefab0f4b94d6e464#64, 0x768f87ba0373f06f#64, 0x5594bc7d1f500342#64, 0x65418b74e41edeff#64,
  0x2e04dd4d9cb1377a#64, 0x2a0677fb6dc95a0a#64, 0x062246c7bab9bd73#64, 0xebc6e2c5e235f619#64,
  0xfacdd8e4d561a3a0#64, 0xbf5b96314fdd204d#64, 0x8a8b532792a41ad7#64, 0x575a39f46b277434#64
]

def u64Cert : u64 := 0x3f5b2c08dc204ae4#64
def u65Cert : u64 := 0x7128f21c65f8eef5#64
def obsVHi : u64 := 0xffffffff00000000#64

def obsRowCombAux (tbl : Vector u64 64) (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 =>
    obsRowCombAux tbl d k ^^^
      if h : k < 64 then (if d.getLsbD k then tbl[k] else 0#64) else 0#64

lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by
  decide +kernel

lemma obsLin_swap (tbl : Vector u64 64) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (d : u64) :
    (gf2InnerProduct f.mask (obsRowCombAux tbl d 64) ^^
      (f.c1 && gf2InnerProduct d (BitVec.allOnes 64)) ^^
      (f.chi && gf2InnerProduct d obsVHi)) = false := by
  suffices h : ∀ k ≤ 64, (gf2InnerProduct f.mask (obsRowCombAux tbl d k) ^^
      (f.c1 && gf2DotAux k d (BitVec.allOnes 64)) ^^
      (f.chi && gf2DotAux k d obsVHi)) = false by
    simpa only [gf2InnerProduct] using h 64 le_rfl
  intro k hk
  induction k with
  | zero => simp only [obsRowCombAux, gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false]
  | succ k ih =>
    have hk' : k < 64 := by omega
    simp only [obsRowCombAux, hk', ↓reduceDIte]
    rw [gf2DotAux, gf2DotAux, BitVec.getLsbD_allOnes,
      decide_eq_true hk', obsVHi_getLsbD ⟨k, hk'⟩, gf2Dot_xor_right, gf2Dot_ite_zero_right]
    have hstep : ∀ A B C D E c1 chi h : Bool,
        (A ^^ (c1 && B) ^^ (chi && C)) = false →
        (E ^^ c1 ^^ (chi && h)) = false →
        ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
      decide
    exact hstep _ _ _ _ _ _ _ _ (ih (by omega)) (hrow ⟨k, hk'⟩)

def bitWeight (v : u64) : ℕ :=
  (Finset.univ.filter (fun t : Fin 64 => v.getLsbD t.val = true)).card

structure DualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Prop where
  rowComb : ∀ j : Fin 64, obsRowCombAux tbl rows[j] 64 = BitVec.twoPow 64 j.val
  dot_allOnes : ∀ j : Fin 64, gf2InnerProduct rows[j] (BitVec.allOnes 64) = u64c.getLsbD j.val
  dot_vHi : ∀ j : Fin 64, gf2InnerProduct rows[j] obsVHi = u65c.getLsbD j.val
  weight_u64 : 5 ≤ bitWeight u64c
  weight_u65 : 5 ≤ bitWeight u65c
  weight_xor : 5 ≤ bitWeight (u64c ^^^ u65c)

def checkDualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Bool :=
  (List.finRange 64).all (fun j =>
    obsRowCombAux tbl rows[j] 64 == BitVec.twoPow 64 j.val &&
      gf2InnerProduct rows[j] (BitVec.allOnes 64) == u64c.getLsbD j.val &&
      gf2InnerProduct rows[j] obsVHi == u65c.getLsbD j.val) &&
  decide (5 ≤ bitWeight u64c) &&
  decide (5 ≤ bitWeight u65c) &&
  decide (5 ≤ bitWeight (u64c ^^^ u65c))

lemma checkDualCert_sound {tbl rows : Vector u64 64} {u64c u65c : u64}
    (h : checkDualCert tbl rows u64c u65c = true) : DualCert tbl rows u64c u65c := by
  simp only [checkDualCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj, h64⟩, h65⟩, hx⟩ := h
  exact ⟨fun j => (hj j).1.1, fun j => (hj j).1.2, fun j => (hj j).2, h64, h65, hx⟩

lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u64c u65c : u64}
    (hc : DualCert tbl rows u64c u65c) (f : ObsAffine) (hcard : f.maskWeight ≤ 4)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := by
  have hbit : ∀ j : Fin 64,
      f.mask.getLsbD j.val = ((f.c1 && u64c.getLsbD j.val) ^^ (f.chi && u65c.getLsbD j.val)) := by
    intro j
    have hs := obsLin_swap tbl f h rows[j]
    rw [hc.rowComb j, hc.dot_allOnes j, hc.dot_vHi j, gf2Dot_unit_right f.mask j] at hs
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ c) = false → a = (b ^^ c)) _ _ _ hs
  have hweight : ∀ V : u64, 5 ≤ bitWeight V →
      (∀ t : Fin 64, f.mask.getLsbD t.val = V.getLsbD t.val) → False := by
    intro V hV hm
    have h5 : 5 ≤ f.maskWeight := by
      unfold ObsAffine.maskWeight
      refine hV.trans (Finset.card_le_card fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [hm t]
    omega
  cases hc1 : f.c1 <;> cases hchi : f.chi
  · apply ObsAffine.ext
    · change f.mask = 0#64
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_zero, hbit ⟨i, hi⟩, hc1, hchi]
      rfl
    · exact hc1
    · exact hchi
  · exact (hweight u65c hc.weight_u65 fun t => by
      rw [hbit t, hc1, hchi, Bool.false_and, Bool.true_and, Bool.false_xor]).elim
  · exact (hweight u64c hc.weight_u64 fun t => by
      rw [hbit t, hc1, hchi, Bool.true_and, Bool.false_and, Bool.xor_false]).elim
  · exact (hweight (u64c ^^^ u65c) hc.weight_xor fun t => by
      rw [hbit t, hc1, hchi, BitVec.getLsbD_xor, Bool.true_and, Bool.true_and]).elim

lemma obsTableCheck_sound {obs : u64 → u64} {tbl rows : Vector u64 64} {u64c u65c : u64}
    {seeds neTbl : Vector u64 48}
    (hlow : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hneEq : ∀ r : Fin 48, obs seeds[r] = neTbl[r])
    (hcov : obsTableCheck tbl = true)
    (hneObsEq : checkNeObsEq tbl = true)
    (hxorZero : checkXorZero tbl = true)
    (hneTbl : checkNeTable seeds neTbl = true)
    (hdual : checkDualCert tbl rows u64c u65c = true) :
    EvenParityObsProps obs := by
  have hnot : ∀ {v : u64} {i : Fin 64}, (~~~v).getLsbD i.val = true → v.getLsbD i.val = false := by
    intro v i hf
    simpa [BitVec.getLsbD_not, i.isLt] using hf
  have hxor_ne : ∀ x y : Bool, (x ^^ y) = true → x ≠ y := by decide
  have hdual' := checkDualCert_sound hdual
  simp only [obsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hcov
  obtain ⟨⟨⟨⟨⟨hLo1, hLo0⟩, hHi0⟩, hHi1⟩, hLow5⟩, hPair⟩ := hcov
  refine ⟨⟨fun S i _ hS => ?_, fun S i _ hS => ?_, fun S i j _ hS hij => ?_⟩, hlow,
    fun S i _ hS => ?_, fun S i _ hS => ?_,
    fun b₀ i S hb₀ hi _ hS => ?_, fun b₀ m i hb₀ hm hi => ?_,
    fun b₀ i hb₀ hi => ?_,
    fun S i j _ hS => ?_, fun b k i j hk => ?_, fun c k l i hk => ?_,
    checkNeObsEq_sound heq hneObsEq,
    checkXorZero_sound heq hxorZero,
    fun S l i _ hS hli => ?_,
    checkNeTable_sound hneEq hneTbl,
    fun i j => ?_, fun i => ?_, fun k i₀ i₁ i₂ c hk => ?_, fun k i₀ i₁ i₂ i₃ c hk => ?_,
    fun a m i₀ i₁ i₂ ha hm h01 h02 h12 => ?_⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo1 i
    have hr : r.val < 32 := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi0 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hr], by rw [heq r]; exact hnot hb⟩
  · obtain ⟨⟨⟨_, hP6⟩, _⟩, _⟩ := hPair i
    have hbit := congrArg (fun v : u64 => v.getLsbD j.val) hP6
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    have hr : r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], ?_⟩
    rw [heq r]
    cases hi : tbl[r].getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; rw [hb]; decide
    · simp only [hi, ↓reduceIte] at hb; rw [hnot hb]; decide
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo0 i
    have hr : r.val < 32 := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hnot hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi1 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hr], by rw [heq r]; exact hb⟩
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).1.1
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    refine ⟨seed64 r, ?_, fun p hpS => ?_, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).1.2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, fun p hp5 => ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_lo_hi r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val hp5 p.isLt, decide_eq_true hp.1]
  · obtain ⟨_, hP8⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP8 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
  · cases b
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, hP2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP2 j
      have hr : r.val < 32 := of_decide_eq_true hp
      refine ⟨seed64 r, by rw [seed64_getLsbD_hi r k.val hk k.isLt, decide_eq_false (by omega)], ?_⟩
      rw [heq r]
      cases hi : tbl[r].getLsbD i.val
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; exact (hnot hb).symm
      · simp only [hi, ↓reduceIte] at hb; exact hb.symm
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hP3⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP3 j
      have hr : 32 ≤ r.val := of_decide_eq_true hp
      refine ⟨seed64 r, by rw [seed64_getLsbD_hi r k.val hk k.isLt, decide_eq_true hr], ?_⟩
      rw [heq r]
      cases hi : tbl[r].getLsbD i.val
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; exact (hnot hb).symm
      · simp only [hi, ↓reduceIte] at hb; exact hb.symm
  · cases c
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP4⟩, _⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP4 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt, Bool.xor_false]
      exact hxor_ne _ _ hp
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hP5⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP5 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
      exact (by decide : ∀ x y : Bool, (!(x ^^ y)) = true → (x ^^ true) ≠ y) _ _ hp
  · obtain ⟨⟨_, hP7⟩, _⟩ := hPair l
    have hbit := congrArg (fun v : u64 => v.getLsbD i.val) hP7
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, i.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hli.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hp.2, by rw [heq r]; exact hnot hb⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨hP1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP1 j
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    exact ⟨seed64 r, fun p hp5 => by rw [seed64_getLsbD_hi r p.val hp5 p.isLt,
      decide_eq_true hp.1], by rw [heq r]; exact hp.2, by rw [heq r]; exact hnot hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi1 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hp5 => by rw [seed64_getLsbD_hi r p.val hp5 p.isLt,
      decide_eq_true hr], by rw [heq r]; exact hb⟩
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val, c, true⟩
    have hfw : f.maskWeight ≤ 4 := by
      have h1 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₀) (ObsAffine.obsBit i₁)
      have h2 := ObsAffine.maskWeight_xor_le
        (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁) (ObsAffine.obsBit i₂)
      have := ObsAffine.maskWeight_obsBit i₀
      have := ObsAffine.maskWeight_obsBit i₁
      have := ObsAffine.maskWeight_obsBit i₂
      have hmw : f.maskWeight = (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          ObsAffine.obsBit i₂).maskWeight := rfl
      omega
    have h0 := hdual'.lin_indep f hfw fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.true_and]
      rw [← hr, Bool.xor_self]
    have hchi := congrArg ObsAffine.chi h0
    exact Bool.noConfusion hchi
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
        BitVec.twoPow 64 i₂.val ^^^ BitVec.twoPow 64 i₃.val, c, true⟩
    have hfw : f.maskWeight ≤ 4 := by
      have h1 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₀) (ObsAffine.obsBit i₁)
      have h2 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₂) (ObsAffine.obsBit i₃)
      have h3 := ObsAffine.maskWeight_xor_le
        (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁)
        (ObsAffine.obsBit i₂ ^^^ ObsAffine.obsBit i₃)
      have := ObsAffine.maskWeight_obsBit i₀
      have := ObsAffine.maskWeight_obsBit i₁
      have := ObsAffine.maskWeight_obsBit i₂
      have := ObsAffine.maskWeight_obsBit i₃
      have hmask : (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          (ObsAffine.obsBit i₂ ^^^ ObsAffine.obsBit i₃)).mask = f.mask := by
        change (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) ^^^
          (BitVec.twoPow 64 i₂.val ^^^ BitVec.twoPow 64 i₃.val) = f.mask
        simp only [f, BitVec.xor_assoc]
      have hmw : f.maskWeight = (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          (ObsAffine.obsBit i₂ ^^^ ObsAffine.obsBit i₃)).maskWeight := by
        simp only [ObsAffine.maskWeight, hmask]
      omega
    have h0 := hdual'.lin_indep f hfw fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.true_and]
      rw [← hr, Bool.xor_self]
    have hchi := congrArg ObsAffine.chi h0
    exact Bool.noConfusion hchi
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val, false, false⟩
    have hfw : f.maskWeight ≤ 4 := by
      have h1 := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit i₀) (ObsAffine.obsBit i₁)
      have h2 := ObsAffine.maskWeight_xor_le
        (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁) (ObsAffine.obsBit i₂)
      have := ObsAffine.maskWeight_obsBit i₀
      have := ObsAffine.maskWeight_obsBit i₁
      have := ObsAffine.maskWeight_obsBit i₂
      have hmw : f.maskWeight = (ObsAffine.obsBit i₀ ^^^ ObsAffine.obsBit i₁ ^^^
          ObsAffine.obsBit i₂).maskWeight := rfl
      omega
    have h0 := hdual'.lin_indep f hfw fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r a.val ha a.isLt, seed64_getLsbD_hi r m.val hm m.isLt,
        Bool.xor_self] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.false_and, Bool.xor_false]
      exact hr.symm
    have hm0 := congrArg (fun x : ObsAffine => x.mask.getLsbD i₀.val) h0
    simp only [f, BitVec.getLsbD_xor, twoPow_getLsbD, decide_true,
      decide_eq_false h01, decide_eq_false h02, Bool.xor_false] at hm0
    have hz : (0 : ObsAffine).mask.getLsbD i₀.val = false := BitVec.getLsbD_zero
    rw [hz] at hm0
    exact Bool.noConfusion hm0

lemma decorationSeed11_empirical_props : EvenParityObsProps (decorationObs 1 1) :=
  obsTableCheck_sound decorationObs11_low5 obsTable_eq neTable_eq
    (show obsTableCheck obsTable = true by decide +kernel)
    (show checkNeObsEq obsTable = true by decide +kernel)
    (show checkXorZero obsTable = true by decide +kernel)
    (show checkNeTable neSeeds neTable = true by decide +kernel)
    (show checkDualCert obsTable dualRows u64Cert u65Cert = true by decide +kernel)

structure EvenParityInv extends InvCircuit where
  hobs : EvenParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

structure Covered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6

structure OneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_sub : outputsOf I.c .obs ⊆ lowBits 5
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 7

structure TwoSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 2)
  obs_eq : outputsOf I.c .obs = lowBits 5
  mix_card : (outputsOf I.c .mix).card = 3

lemma EvenParityObsProps.highBit_zero_obs_false {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = false := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_false {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma EvenParityObsProps.highBit_one_obs_true {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = true ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma not_const_highBit (k : Fin 64) (b : Bool) : ¬ ∀ w : u64, w.getLsbD k.val = b := by
  intro h
  have h0 := h 0#64
  have h1 := h (BitVec.twoPow 64 k.val)
  rw [BitVec.getLsbD_zero] at h0
  rw [twoPow_getLsbD k k, decide_eq_true rfl] at h1
  rw [← h0] at h1
  exact Bool.noConfusion h1

lemma not_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((!(obs w).getLsbD i.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.highBit_one_obs_true hx i
  have hspec := h w
  rw [hi, hhigh, Bool.not_true, Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

lemma obs_xor_obs_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hij⟩ := hobs.hiBit_obs_eq true x i j hx
  have hspec := h w
  rw [hij, Bool.xor_self, Bool.false_and, hhigh] at hspec
  exact Bool.false_ne_true hspec

lemma const_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (c ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  cases c
  · exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa using h w
  · obtain ⟨w, hlow, hi⟩ := hobs.highBit_zero_obs_false hx i
    have hspec := h w
    rw [hi, Bool.false_and, Bool.xor_false, hlow] at hspec
    exact Bool.noConfusion hspec

lemma const_xor_obsXor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (c ^^ (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hbit, hij⟩ := hobs.hiBit_obs_eq (!c) x i j hx
  have hspec := h w
  rw [hij, Bool.xor_self, Bool.false_and, Bool.xor_false, hbit] at hspec
  cases c <;> exact Bool.noConfusion hspec

lemma obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (c : Bool) (l i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val ^^ c) ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.hiBit_ne_obs_and_zero c x l i hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma obs_xor_obsXor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l i j x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^
      (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hij⟩ := hobs.hiBit_ne_obs_and_obs_eq x l i j hx
  have hw := h w
  rw [hij, Bool.xor_self, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma obs_xor_obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l p i x : Fin 64) (hx : 5 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ^^
      ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  by_cases hlp : l = p
  · subst hlp
    exact hobs.obs_and_ne_highBit i x hx Y fun w => by simpa [Bool.xor_self] using h w
  · obtain ⟨w, hne, hi⟩ := hobs.hiBit_ne_obs_xor_and_zero x l p i hx hlp
    have hw := h w
    rw [hi, Bool.false_and, Bool.xor_false] at hw
    exact hne hw

lemma and_xor_and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l i x : Fin 64) (hx : 5 ≤ x.val) (Y₁ Y₂ : u64 → Bool) :
    ¬ ∀ w : u64, (((obs w).getLsbD l.val && Y₁ w) ^^ ((obs w).getLsbD i.val && Y₂ w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hl, hi⟩ := hobs.highAll_one_obs_zero_zero l i
  have hw := h w
  rw [hl, hi, Bool.false_and, Bool.false_and, Bool.xor_false, hhigh x hx] at hw
  exact Bool.noConfusion hw

lemma affine1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val = ((obs w).getLsbD i.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.tripleAffine_ne_highBit x i 0 0 c hx
  apply hw
  rw [h w]
  exact (by decide : ∀ a b e : Bool, (a ^^ e) = (a ^^ b ^^ b ^^ e)) _ _ _

lemma affine2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.quadAffine_ne_highBit x i j 0 0 c hx
  apply hw
  rw [h w]
  exact (by decide : ∀ a b d e : Bool, (a ^^ b ^^ e) = (a ^^ b ^^ d ^^ d ^^ e)) _ _ _ _

lemma affine3_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j l x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val =
      ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ (obs w).getLsbD l.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.tripleAffine_ne_highBit x i j l c hx
  exact hw (h w)

lemma affine4_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i j l p x : Fin 64) (c : Bool) (hx : 5 ≤ x.val) :
    ¬ ∀ w : u64, w.getLsbD x.val =
      ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^
        (obs w).getLsbD l.val ^^ (obs w).getLsbD p.val ^^ c) := by
  intro h
  obtain ⟨w, hw⟩ := hobs.quadAffine_ne_highBit x i j l p c hx
  exact hw (h w)

lemma obs_ne_xor_seedBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (i a m : Fin 64) (ham : a ≠ m)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hLoHi : ∀ (lo hi : Fin 64), lo.val < 5 → 5 ≤ hi.val →
      (∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False := by
    intro lo hi hlo hhi h'
    by_cases hio : i = lo
    · subst hio
      have hw := h' (BitVec.twoPow 64 hi.val)
      rw [hobs.low_lt5 _ _ hlo, twoPow_getLsbD hi i, twoPow_getLsbD hi hi,
        decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {hi} i lo (by simp)
        (by simpa using hhi) hio
      have hw := h' w
      rw [hhigh hi (Finset.mem_singleton_self hi), Bool.xor_false, ← hobs.low_lt5 _ _ hlo] at hw
      exact hne hw
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hwa, hwm, hi⟩ := hobs.highPair_flip false ha5 hm5 i
      have hw := h w
      rw [hi, hwa, hwm] at hw
      exact Bool.noConfusion hw
    · exact hLoHi m a (by omega) ha5 fun w => by rw [h w, Bool.xor_comm]
  · by_cases hm5 : 5 ≤ m.val
    · exact hLoHi a m (by omega) hm5 h
    · by_cases hi5 : i.val < 5
      · exact highBit_ne_boolBin_bits (a := a) (b := i) (m := m)
          (by intro h'; subst h'; have hw := h (BitVec.twoPow 64 m.val)
              rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD m a, twoPow_getLsbD m m,
                decide_eq_false ham, decide_eq_true rfl] at hw; exact Bool.noConfusion hw)
          (by intro h'; subst h'; have hw := h (BitVec.twoPow 64 a.val)
              rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD a a, twoPow_getLsbD a m,
                decide_eq_true rfl, decide_eq_false ham.symm] at hw; exact Bool.noConfusion hw)
          true (fun w => by rw [← hobs.low_lt5 _ _ hi5, h w]; rfl)
      · have hia : i ≠ a := fun h' => hi5 (h' ▸ by omega)
        have him : i ≠ m := fun h' => hi5 (h' ▸ by omega)
        obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits ⟨5, by decide⟩ ⟨5, by decide⟩
          i a m le_rfl le_rfl hia him ham
        apply hw
        rw [Bool.xor_self, hobs.low_lt5 _ _ (by omega : a.val < 5),
          hobs.low_lt5 _ _ (by omega : m.val < 5), h w]
        exact (by decide : ∀ x y : Bool, false = ((x ^^ y) ^^ x ^^ y)) _ _

lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    (l a m : Fin 64) (ham : a ≠ m) (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val && Y w) = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  intro h
  obtain ⟨w, hne, hl⟩ := hobs.highBits_ne_obs_false a m l ha hm ham
  have hw := h w
  rw [hl, Bool.false_and] at hw
  exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)

/-! ### Case 1: Pure-obs high bit (`5 ≤ k.val`) is impossible for `c.size ≤ 3` -/

inductive ObsDepth1 (obs : u64 → u64) (f : u64 → Bool) : Prop
  | const (b : Bool) : (∀ w, f w = b) → ObsDepth1 obs f
  | xor2 (i j : Fin 64) : (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) → ObsDepth1 obs f
  | and2 (i j : Fin 64) : (∀ w, f w = ((obs w).getLsbD i.val && (obs w).getLsbD j.val)) → ObsDepth1 obs f

lemma obsGate0_shape (I : EvenParityInv) {r₀ : Fin I.c.size} (hr₀ : r₀.val = 0)
    (hng : (wireClass I.c (.gate r₀)).hasGuess = false) :
    ObsDepth1 I.obs (fun w => I.tr w (.gate r₀)) := by
  by_cases hc : wireClass I.c (.gate r₀) = .const
  · exact .const (I.tr 0#64 (.gate r₀)) fun w =>
      trace_const_of_empty_support I.c _ hc (I.env w) (I.env 0#64)
  obtain ⟨G⟩ := binGate_of_nonconst I.c r₀ hc
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng)
  have hleaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r₀) → (wireClass I.c u).hasGuess = false →
      ∃ i : Fin 64, u = .input (Fin.castAdd _ i) := fun u hult hu =>
    (wire_cases_guessFree hu).resolve_right fun ⟨k, hk, _⟩ => by
      have : k.val < r₀.val := hult k hk; omega
  obtain ⟨i, hi⟩ := hleaf G.lhs G.lhs_lt hl
  obtain ⟨j, hj⟩ := hleaf G.rhs G.rhs_lt hr
  cases his : G.isXor
  · exact .and2 i j fun w => by
      rw [InvCircuit.tr, G.trace_eq, his, boolBin_false, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr,
        I.tr_obs, I.tr_obs]
  · exact .xor2 i j fun w => by
      rw [InvCircuit.tr, G.trace_eq, his, boolBin_true, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr,
        I.tr_obs, I.tr_obs]

lemma obsDepth1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) {f : u64 → Bool} (hf : ObsDepth1 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = f w) : False := by
  cases hf with
  | const b hb => exact not_const_highBit k b fun w => (h w).trans (hb w)
  | xor2 i j hij =>
    exact affine2_ne_highBit hobs i j k false hk fun w => by
      rw [h w, hij w, Bool.xor_false]
  | and2 i j hij =>
    exact hobs.obs_and_ne_highBit i k hk (fun w => (obs w).getLsbD j.val) fun w =>
      ((h w).trans (hij w)).symm

/-- Kill `w[k] = boolBin isXor (f w) (g w)` when `f` is a depth-1 gate and `g` is a depth-1 gate or obs input. -/
lemma obsDepth1_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : (∃ i : Fin 64, ∀ w, f w = (obs w).getLsbD i.val) ∨ ObsDepth1 obs f)
    (hg : (∃ i : Fin 64, ∀ w, g w = (obs w).getLsbD i.val) ∨ ObsDepth1 obs g)
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor (f w) (g w)) : False := by
  have hAnd : ∀ {u v : u64 → Bool},
      ((∃ i : Fin 64, ∀ w, u w = (obs w).getLsbD i.val) ∨ ObsDepth1 obs u) →
      (∀ w : u64, w.getLsbD k.val = (u w && v w)) →
      (∀ w, u w = true) ∨ False := by
    intro u v hu huv
    rcases hu with ⟨i, hi⟩ | hD
    · exact Or.inr (hobs.obs_and_ne_highBit i k hk v fun w => by rw [huv w, hi w])
    · cases hD with
      | const b hb =>
        cases b
        · exact Or.inr (not_const_highBit k false fun w => by rw [huv w, hb w, Bool.false_and])
        · exact Or.inl hb
      | xor2 i j hij =>
        exact Or.inr (obs_xor_obs_and_ne_highBit hobs i j k hk v fun w => by
          rw [huv w, hij w])
      | and2 i j hij =>
        exact Or.inr (hobs.obs_and_ne_highBit i k hk
          (fun w => (obs w).getLsbD j.val && v w) fun w => by rw [huv w, hij w, Bool.and_assoc])
  cases isXor
  · rcases hAnd hf (fun w => by simpa [boolBin_false] using h w) with hf1 | hF
    · rcases hg with ⟨i, hi⟩ | hD
      · exact affine1_ne_highBit hobs i k false hk fun w => by
          rw [h w, boolBin_false, hf1 w, Bool.true_and, hi w, Bool.xor_false]
      · exact obsDepth1_ne_highBit hobs hk hD fun w => by
          rw [h w, boolBin_false, hf1 w, Bool.true_and]
    · exact hF
  · rcases hf with ⟨i, hi⟩ | hfD <;> rcases hg with ⟨j, hj⟩ | hgD
    · exact affine2_ne_highBit hobs i j k false hk fun w => by
        rw [h w, boolBin_true, hi w, hj w, Bool.xor_false]
    · cases hgD with
      | const b hb =>
        exact affine1_ne_highBit hobs i k b hk fun w => by
          rw [h w, boolBin_true, hi w, hb w]
      | xor2 p q hpq =>
        exact affine3_ne_highBit hobs i p q k false hk fun w => by
          rw [h w, boolBin_true, hi w, hpq w]; simp only [Bool.xor_assoc, Bool.xor_false]
      | and2 p q hpq =>
        exact obs_xor_and_ne_highBit hobs false i p k hk
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [h w, boolBin_true, hi w, hpq w, Bool.xor_false]
    · cases hfD with
      | const b hb =>
        exact affine1_ne_highBit hobs j k b hk fun w => by
          rw [h w, boolBin_true, hb w, hj w, Bool.xor_comm]
      | xor2 p q hpq =>
        exact affine3_ne_highBit hobs p q j k false hk fun w => by
          rw [h w, boolBin_true, hpq w, hj w, Bool.xor_false]
      | and2 p q hpq =>
        exact obs_xor_and_ne_highBit hobs false j p k hk
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [h w, boolBin_true, hpq w, hj w, Bool.xor_false, Bool.xor_comm]
    · cases hfD with
      | const b₁ hb₁ =>
        cases hgD with
        | const b₂ hb₂ =>
          exact not_const_highBit k (b₁ ^^ b₂) fun w => by
            rw [h w, boolBin_true, hb₁ w, hb₂ w]
        | xor2 p q hpq =>
          exact affine2_ne_highBit hobs p q k b₁ hk fun w => by
            rw [h w, boolBin_true, hb₁ w, hpq w, Bool.xor_comm]
        | and2 p q hpq =>
          exact const_xor_and_ne_highBit hobs b₁ p k hk
            (fun w => (obs w).getLsbD q.val) fun w => by rw [h w, boolBin_true, hb₁ w, hpq w]
      | xor2 i j hij =>
        cases hgD with
        | const b₂ hb₂ =>
          exact affine2_ne_highBit hobs i j k b₂ hk fun w => by
            rw [h w, boolBin_true, hij w, hb₂ w]
        | xor2 p q hpq =>
          exact affine4_ne_highBit hobs i j p q k false hk fun w => by
            rw [h w, boolBin_true, hij w, hpq w]; simp only [Bool.xor_assoc, Bool.xor_false]
        | and2 p q hpq =>
          exact obs_xor_obs_xor_and_ne_highBit hobs i j p k hk
            (fun w => (obs w).getLsbD q.val) fun w => by rw [h w, boolBin_true, hij w, hpq w]
      | and2 i j hij =>
        cases hgD with
        | const b₂ hb₂ =>
          exact const_xor_and_ne_highBit hobs b₂ i k hk
            (fun w => (obs w).getLsbD j.val) fun w => by
              rw [h w, boolBin_true, hij w, hb₂ w, Bool.xor_comm]
        | xor2 p q hpq =>
          exact obs_xor_obs_xor_and_ne_highBit hobs p q i k hk
            (fun w => (obs w).getLsbD j.val) fun w => by
              rw [h w, boolBin_true, hij w, hpq w, Bool.xor_comm]
        | and2 p q hpq =>
          exact and_xor_and_ne_highBit hobs i p k hk
            (fun w => (obs w).getLsbD j.val) (fun w => (obs w).getLsbD q.val) fun w => by
              rw [h w, boolBin_true, hij w, hpq w]

/-- Every depth-≤2 pure-obs gate (in a circuit of size ≤ 3) falls into one of these shapes. -/
inductive ObsDepth2 (obs : u64 → u64) (f : u64 → Bool) : Prop
  | const (b : Bool) : (∀ w, f w = b) → ObsDepth2 obs f
  | bit (i : Fin 64) (c : Bool) : (∀ w, f w = ((obs w).getLsbD i.val ^^ c)) → ObsDepth2 obs f
  | xor2 (i j : Fin 64) (c : Bool) :
      (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ c)) → ObsDepth2 obs f
  | xor3 (i j l : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val ^^ (obs w).getLsbD l.val)) →
      ObsDepth2 obs f
  | andBit (i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = ((obs w).getLsbD i.val && Y w)) → ObsDepth2 obs f
  | andXor (i j : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = (((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) && Y w)) → ObsDepth2 obs f
  | xorBitAnd (l i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w))) → ObsDepth2 obs f
  | xorConstAnd (c : Bool) (i : Fin 64) (Y : u64 → Bool) :
      (∀ w, f w = (c ^^ ((obs w).getLsbD i.val && Y w))) → ObsDepth2 obs f

lemma obsDepth2_of_input_bin {obs : u64 → u64} (isXor : Bool) (i : Fin 64) {g : u64 → Bool}
    (hg : ObsDepth1 obs g) :
    ObsDepth2 obs (fun w => boolBin isXor ((obs w).getLsbD i.val) (g w)) := by
  cases isXor
  · exact .andBit i g fun w => rfl
  · cases hg with
    | const b hb => exact .bit i b fun w => by rw [boolBin_true, hb w]
    | xor2 p q hpq => exact .xor3 i p q fun w => by rw [boolBin_true, hpq w, Bool.xor_assoc]
    | and2 p q hpq =>
      exact .xorBitAnd i p (fun w => (obs w).getLsbD q.val) fun w => by
        rw [boolBin_true, hpq w]

lemma obsDepth2_of_depth1 {obs : u64 → u64} {f : u64 → Bool} (hf : ObsDepth1 obs f) :
    ObsDepth2 obs f := by
  cases hf with
  | const b hb => exact .const b hb
  | xor2 i j hij => exact .xor2 i j false fun w => by rw [hij w, Bool.xor_false]
  | and2 i j hij => exact .andBit i (fun w => (obs w).getLsbD j.val) hij

lemma obsDepth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) {f : u64 → Bool} (hf : ObsDepth2 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = f w) : False := by
  cases hf with
  | const b hb => exact not_const_highBit k b fun w => (h w).trans (hb w)
  | bit i c hc => exact affine1_ne_highBit hobs i k c hk fun w => (h w).trans (hc w)
  | xor2 i j c hc => exact affine2_ne_highBit hobs i j k c hk fun w => (h w).trans (hc w)
  | xor3 i j l hl =>
    exact affine3_ne_highBit hobs i j l k false hk fun w => by
      rw [h w, hl w, Bool.xor_false]
  | andBit i Y hY => exact hobs.obs_and_ne_highBit i k hk Y fun w => ((h w).trans (hY w)).symm
  | andXor i j Y hY =>
    exact obs_xor_obs_and_ne_highBit hobs i j k hk Y fun w => ((h w).trans (hY w)).symm
  | xorBitAnd l i Y hY =>
    exact obs_xor_and_ne_highBit hobs false l i k hk Y fun w => by rw [h w, hY w, Bool.xor_false]
  | xorConstAnd c i Y hY =>
    exact const_xor_and_ne_highBit hobs c i k hk Y fun w => ((h w).trans (hY w)).symm

/-- Kill `w[k] = boolBin isXor ((obs w)[p]) (f w)` when `f` has `ObsDepth2`. -/
lemma obs_bin_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) (p : Fin 64) {f : u64 → Bool}
    (hf : ObsDepth2 obs f)
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor ((obs w).getLsbD p.val) (f w)) : False := by
  cases isXor
  · exact hobs.obs_and_ne_highBit p k hk f fun w => (h w).symm
  · cases hf with
    | const b hb =>
      exact affine1_ne_highBit hobs p k b hk fun w => by rw [h w, boolBin_true, hb w]
    | bit i c hc =>
      exact affine2_ne_highBit hobs p i k c hk fun w => by
        rw [h w, boolBin_true, hc w, Bool.xor_assoc]
    | xor2 i j c hc =>
      exact affine3_ne_highBit hobs p i j k c hk fun w => by
        rw [h w, boolBin_true, hc w]; simp only [Bool.xor_assoc]
    | xor3 i j l hl =>
      exact affine4_ne_highBit hobs p i j l k false hk fun w => by
        rw [h w, boolBin_true, hl w]; simp only [Bool.xor_assoc, Bool.xor_false]
    | andBit i Y hY =>
      exact obs_xor_and_ne_highBit hobs false p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_false]
    | andXor i j Y hY =>
      exact obs_xor_obsXor_and_ne_highBit hobs p i j k hk Y fun w => by
        rw [h w, boolBin_true, hY w]
    | xorBitAnd l i Y hY =>
      exact obs_xor_obs_xor_and_ne_highBit hobs p l i k hk Y fun w => by
        rw [h w, boolBin_true, hY w, Bool.xor_assoc]
    | xorConstAnd c i Y hY =>
      exact obs_xor_and_ne_highBit hobs c p i k hk Y fun w => by
        rw [h w, boolBin_true, hY w]; simp only [Bool.xor_assoc]

/-- Kill `w[k] = boolBin isXor (g0 w) (g1 w)` where `g1` is built from `g0` and obs inputs. -/
lemma obs_gate0_bin_gate1_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {k : Fin 64} (hk : 5 ≤ k.val) (isXor : Bool) {g0 g1 : u64 → Bool}
    (hg0 : ObsDepth1 obs g0)
    (hg1 : ObsDepth1 obs g1 ∨ ∃ (isXor₁ : Bool) (p : Fin 64),
      ∀ w, g1 w = boolBin isXor₁ ((obs w).getLsbD p.val) (g0 w))
    (h : ∀ w : u64, w.getLsbD k.val = boolBin isXor (g0 w) (g1 w)) : False := by
  rcases hg1 with hg1D | ⟨isXor₁, p, hg1E⟩
  · exact obsDepth1_bin_ne_highBit hobs hk isXor (Or.inr hg0) (Or.inr hg1D) h
  · cases isXor
    · cases hg0 with
      | const b hb =>
        cases b
        · exact not_const_highBit k false fun w => by rw [h w, boolBin_false, hb w, Bool.false_and]
        · exact obsDepth2_ne_highBit hobs hk (obsDepth2_of_input_bin isXor₁ p (.const true hb))
            fun w => by rw [h w, boolBin_false, hb w, Bool.true_and, hg1E w, hb w]
      | xor2 i j hij =>
        exact obs_xor_obs_and_ne_highBit hobs i j k hk g1 fun w => by
          rw [h w, boolBin_false, hij w]
      | and2 i j hij =>
        exact hobs.obs_and_ne_highBit i k hk
          (fun w => (obs w).getLsbD j.val && g1 w) fun w => by
            rw [h w, boolBin_false, hij w, Bool.and_assoc]
    · cases isXor₁
      · have hsimp : ∀ w, w.getLsbD k.val = ((!(obs w).getLsbD p.val) && g0 w) := fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_false]
          exact (by decide : ∀ a b : Bool, (a ^^ (b && a)) = ((!b) && a)) _ _
        exact not_obs_and_ne_highBit hobs p k hk g0 fun w => (hsimp w).symm
      · exact affine1_ne_highBit hobs p k false hk fun w => by
          rw [h w, boolBin_true, hg1E w, boolBin_true, Bool.xor_false]
          exact (by decide : ∀ a b : Bool, (a ^^ (b ^^ a)) = b) _ _

/-- Case 1: No circuit of size ≤ 3 can output a high seed bit `w[k]` (`5 ≤ k`) purely from `obs`. -/
lemma high_obs_output_impossible (I : EvenParityInv) {k : Fin 64}
    (hk : k ∈ outputsOf I.c .obs) (hk5 : 5 ≤ k.val) : False := by
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · exact affine1_ne_highBit I.hobs i k false hk5 fun w => by
      rw [← I.tr_output w k, hi, I.tr_obs, Bool.xor_false]
  · have := mem_outputsOf.mp hk; rw [hj, wireClass_natAdd] at this; simp at this
  · have hrO : r ∈ gatesOf I.c .obs := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
    have hr3 : r.val < 3 := lt_of_lt_of_le r.isLt I.hsize
    have hng_r : (wireClass I.c (.gate r)).hasGuess = false := by rw [mem_gatesOf.mp hrO]
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
    · exact obsDepth1_ne_highBit I.hobs hk5 (obsGate0_shape I hr0 hng_r)
        fun w => (I.tr_gate_of_output hr w).symm
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng_r)
      have harg : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          (∃ i : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD i.val) ∨
          ObsDepth1 I.obs (fun w => I.tr w u) := fun u hult hu => by
        rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
        · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
        · have hj0 : j.val = 0 := by have : j.val < r.val := hult j rfl; omega
          have hjng : (wireClass I.c (.gate j)).hasGuess = false := by
            rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]
          exact Or.inr (obsGate0_shape I hj0 hjng)
      exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
        (harg G.lhs G.lhs_lt hl) (harg G.rhs G.rhs_lt hr')
        fun w => (I.tr_gate_of_output hr w).symm.trans (G.trace_eq (I.env w))
    · obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [mem_gatesOf.mp hrO])
      have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng_r)
      let r₀ : Fin I.c.size := ⟨0, by omega⟩
      let r₁ : Fin I.c.size := ⟨1, by omega⟩
      have hgate1_shape : (wireClass I.c (.gate r₁)).hasGuess = false →
          ObsDepth1 I.obs (fun w => I.tr w (.gate r₁)) ∨
          ((wireClass I.c (.gate r₀)).hasGuess = false ∧
            ∃ (isXor₁ : Bool) (p : Fin 64),
              ∀ w, I.tr w (.gate r₁) = boolBin isXor₁ ((I.obs w).getLsbD p.val) (I.tr w (.gate r₀))) := by
        intro h1ng
        by_cases hc1 : wireClass I.c (.gate r₁) = .const
        · exact Or.inl (.const (I.tr 0#64 (.gate r₁)) fun w =>
            trace_const_of_empty_support I.c _ hc1 (I.env w) (I.env 0#64))
        obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ hc1
        have ⟨hl₁, hr₁⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasGuess G₁.wireClass_eq.symm).trans h1ng)
        have hchild1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ j, u = .gate j → j < r₁) → (wireClass I.c u).hasGuess = false →
            (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
            (u = .gate r₀ ∧ (wireClass I.c (.gate r₀)).hasGuess = false) := fun u hult hu => by
          rcases wire_cases_guessFree hu with h | ⟨j, rfl, hjG⟩
          · exact Or.inl h
          · have hjeq : j = r₀ := Fin.ext (by have : j.val < r₁.val := hult j rfl; simp [r₀, r₁] at this ⊢; omega)
            subst hjeq
            exact Or.inr ⟨rfl, by rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]⟩
        rcases hchild1 G₁.lhs G₁.lhs_lt hl₁ with ⟨i, hi⟩ | ⟨hL0, h0ng⟩ <;>
          rcases hchild1 G₁.rhs G₁.rhs_lt hr₁ with ⟨j, hj⟩ | ⟨hR0, h0ng'⟩
        · left
          cases his : G₁.isXor
          · exact .and2 i j fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, boolBin_false, hi, hj, ← InvCircuit.tr,
                ← InvCircuit.tr, I.tr_obs, I.tr_obs]
          · exact .xor2 i j fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, boolBin_true, hi, hj, ← InvCircuit.tr,
                ← InvCircuit.tr, I.tr_obs, I.tr_obs]
        · exact Or.inr ⟨h0ng', G₁.isXor, i, fun w => by
            rw [InvCircuit.tr, G₁.trace_eq, hi, hR0, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs]⟩
        · exact Or.inr ⟨h0ng, G₁.isXor, j, fun w => by
            rw [InvCircuit.tr, G₁.trace_eq, hL0, hj, boolBin_comm, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs]⟩
        · left
          cases his : G₁.isXor
          · have heq : (fun w => I.tr w (.gate r₁)) = (fun w => I.tr w (.gate r₀)) := funext fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, hL0, hR0, boolBin_false, Bool.and_self]
            rw [heq]; exact obsGate0_shape I rfl h0ng
          · exact .const false fun w => by
              rw [InvCircuit.tr, G₁.trace_eq, his, hL0, hR0, boolBin_true, Bool.xor_self]
      have hchild2 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, u = .gate j → j < r) → (wireClass I.c u).hasGuess = false →
          (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
          (u = .gate r₀ ∧ (wireClass I.c (.gate r₀)).hasGuess = false) ∨
          (u = .gate r₁ ∧ (wireClass I.c (.gate r₁)).hasGuess = false) := fun u hult hu => by
        rcases wire_cases_guessFree hu with h | ⟨j, rfl, hjG⟩
        · exact Or.inl h
        · have hjlt : j.val < 2 := by have : j.val < r.val := hult j rfl; omega
          have hjng : (wireClass I.c (.gate j)).hasGuess = false := by
            rcases Finset.mem_union.mp hjG with h | h <;> rw [mem_gatesOf.mp h]
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
          · have : j = r₀ := Fin.ext hj0; subst this; exact Or.inr (Or.inl ⟨rfl, hjng⟩)
          · have : j = r₁ := Fin.ext hj1; subst this; exact Or.inr (Or.inr ⟨rfl, hjng⟩)
      have hval : ∀ w : u64, w.getLsbD k.val = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
        fun w => (I.tr_gate_of_output hr w).symm.trans (G.trace_eq (I.env w))
      have hObsGate1 : ∀ (p : Fin 64), (wireClass I.c (.gate r₁)).hasGuess = false →
          (∀ w, w.getLsbD k.val = boolBin G.isXor ((I.obs w).getLsbD p.val) (I.tr w (.gate r₁))) →
          False := fun p h1ng hp => by
        rcases hgate1_shape h1ng with h1D | ⟨h0ng, isXor₁, q, hq⟩
        · exact obs_bin_depth2_ne_highBit I.hobs hk5 G.isXor p (obsDepth2_of_depth1 h1D) hp
        · exact obs_bin_depth2_ne_highBit I.hobs hk5 G.isXor p
            (obsDepth2_of_input_bin isXor₁ q (obsGate0_shape I rfl h0ng))
            fun w => by rw [hp w, hq w]
      have hG0G1 : (wireClass I.c (.gate r₀)).hasGuess = false →
          (wireClass I.c (.gate r₁)).hasGuess = false →
          (∀ w, w.getLsbD k.val = boolBin G.isXor (I.tr w (.gate r₀)) (I.tr w (.gate r₁))) →
          False := fun h0ng h1ng h01 => by
        rcases hgate1_shape h1ng with h1D | ⟨_, isXor₁, q, hq⟩
        · exact obs_gate0_bin_gate1_ne_highBit I.hobs hk5 G.isXor (obsGate0_shape I rfl h0ng)
            (Or.inl h1D) h01
        · exact obs_gate0_bin_gate1_ne_highBit I.hobs hk5 G.isXor (obsGate0_shape I rfl h0ng)
            (Or.inr ⟨isXor₁, q, hq⟩) h01
      rcases hchild2 G.lhs G.lhs_lt hl with ⟨p, hL⟩ | ⟨hL, h0ng⟩ | ⟨hL, h1ng⟩ <;>
        rcases hchild2 G.rhs G.rhs_lt hr' with ⟨q, hR⟩ | ⟨hR, h0ng'⟩ | ⟨hR, h1ng'⟩
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inl ⟨p, fun w => by rw [hL, I.tr_obs]⟩) (Or.inl ⟨q, fun w => by rw [hR, I.tr_obs]⟩) hval
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inl ⟨p, fun w => by rw [hL, I.tr_obs]⟩)
          (Or.inr (hR ▸ obsGate0_shape I rfl h0ng')) hval
      · exact hObsGate1 p h1ng' fun w => by rw [hval w, hL, hR, I.tr_obs]
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inr (hL ▸ obsGate0_shape I rfl h0ng))
          (Or.inl ⟨q, fun w => by rw [hR, I.tr_obs]⟩) hval
      · exact obsDepth1_bin_ne_highBit I.hobs hk5 G.isXor
          (Or.inr (hL ▸ obsGate0_shape I rfl h0ng))
          (Or.inr (hR ▸ obsGate0_shape I rfl h0ng')) hval
      · exact hG0G1 h0ng h1ng' fun w => by rw [hval w, hL, hR]
      · exact hObsGate1 q h1ng fun w => by rw [hval w, hL, hR, boolBin_comm, I.tr_obs]
      · exact hG0G1 h0ng' h1ng fun w => by rw [hval w, hL, hR, boolBin_comm]
      · cases his : G.isXor
        · rcases hgate1_shape h1ng with h1D | ⟨h0ng, isXor₁, q, hq⟩
          · exact obsDepth2_ne_highBit I.hobs hk5 (obsDepth2_of_depth1 h1D) fun w => by
              rw [hval w, his, hL, hR, boolBin_false, Bool.and_self]
          · exact obsDepth2_ne_highBit I.hobs hk5
              (obsDepth2_of_input_bin isXor₁ q (obsGate0_shape I rfl h0ng)) fun w => by
                rw [hval w, his, hL, hR, boolBin_false, Bool.and_self, hq w]
        · exact not_const_highBit k false fun w => by
            rw [hval w, his, hL, hR, boolBin_true, Bool.xor_self]

lemma classify_circuit (I : EvenParityInv) :
    Covered I.toInvCircuit ∨ OneSlack I.toInvCircuit ∨ TwoSlack I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum : (outputsOf I.c .obs).card + (outputsOf I.c .guess).card +
      (outputsOf I.c .mix).card = 64 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0 : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0 ⊢; omega
  have hmix := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hG := gate_classes_card I.c
  have hS58 : (outputsOf I.c .guess).card ≤ 58 := I.toInvCircuit.outputsOf_guess_card_le hle
  have hobsSub5 : outputsOf I.c .obs ⊆ lowBits 5 := fun k hk =>
    mem_lowBits.mpr (by
      by_contra hlt
      exact high_obs_output_impossible I hk (by omega))
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hmixLe3 : (outputsOf I.c .mix).card ≤ 3 := by omega
  by_cases h58 : (outputsOf I.c .guess).card = 58
  · exact Or.inl ⟨by rw [h58] at hcap ⊢; exact le_antisymm hle hcap, hobsSub5, by omega⟩
  · by_cases h57 : (outputsOf I.c .guess).card = 57
    · exact Or.inr (Or.inl ⟨by rw [h57]; exact hle, hobsSub5, by omega⟩)
    · have h56 : (outputsOf I.c .guess).card = 56 := by omega
      exact Or.inr (Or.inr ⟨by rw [h56]; exact hle,
        Finset.eq_of_subset_of_card_le hobsSub5 (by omega), by omega⟩)

/-- Kill `I.tr w (.gate r') = (w[a] ^^ w[m])` when `r'` is a pure-obs gate in a cone of ≤ 2 `.obs`/`.const` gates. -/
lemma obsGate_le2_ne_xor_highSeedBits (I : EvenParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2)
    {a m : Fin 64} (ha : 5 ≤ a.val) (hm : 5 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, b = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 a.val)
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_true, decide_eq_false ham.symm,
      Bool.xor_false] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hbitConst : ∀ (p : Fin 64) (b : Bool),
      ¬ ∀ w : u64, ((I.obs w).getLsbD p.val ^^ b) = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro p b h
    obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip b ha hm p
    have hw := h w
    rw [hwa, hwm, Bool.xor_self, hp] at hw
    cases b <;> simp at hw
  have hxorBitAnd : ∀ (l i : Fin 64) (Y : u64 → Bool),
      ¬ ∀ w : u64, ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val && Y w)) =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro l i Y h
    by_cases hli : l = i
    · subst hli
      exact obs_and_ne_xor_highBits I.hobs l a m ham ha hm (fun w => !(Y w)) fun w => by
        rw [← h w]
        exact (by decide : ∀ x y : Bool, (x && !y) = (x ^^ (x && y))) _ _
    · obtain ⟨w, hlow, hl, hi⟩ := I.hobs.highBits_zero_obs_true_false {a, m} l i
        Finset.card_le_two
        (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact ha
                        · rw [Finset.mem_singleton.mp hp]; exact hm) hli
      have hw := h w
      rw [hl, hi, Bool.false_and, Bool.xor_false,
        hlow a (Finset.mem_insert_self a {m}),
        hlow m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), Bool.xor_self] at hw
      exact Bool.noConfusion hw
  have hxor3 : ∀ (i j l : Fin 64),
      ¬ ∀ w : u64, ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val ^^ (I.obs w).getLsbD l.val) =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro i j l h
    by_cases hij : i = j
    · subst hij
      exact hbitConst l false fun w => by simpa [Bool.xor_self] using h w
    by_cases hil : i = l
    · subst hil
      exact hbitConst j false fun w => by
        have hw := h w
        rw [Bool.xor_comm ((I.obs w).getLsbD i.val), Bool.xor_assoc, Bool.xor_self,
          Bool.xor_false] at hw
        simpa using hw
    by_cases hjl : j = l
    · subst hjl
      exact hbitConst i false fun w => by
        have hw := h w
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hw
        simpa using hw
    obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_xor_highBits a m i j l ha hm hij hil hjl
    exact hw (h w).symm
  have hprev_le1 : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r')).card ≤ 1 := by
    have hrU : r' ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := Finset.mem_union_right _ hr'O
    have hssub := Finset.card_lt_card
      ((Finset.filter_ssubset (p := fun s => s < r')).mpr ⟨r', hrU, lt_irrefl r'⟩)
    have hunion := Finset.card_union_le (gatesOf I.c .const) (gatesOf I.c .obs)
    omega
  have hleaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
      (∃ i : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD i.val) ∨
      ObsDepth1 I.obs (fun w => I.tr w u) := by
    intro u hult hu
    rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨s, rfl, hsG⟩
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    · right
      have hsF : s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
        Finset.mem_filter.mpr ⟨hsG, hult s rfl⟩
      by_cases hsc : wireClass I.c (.gate s) = .const
      · exact .const (I.tr 0#64 (.gate s)) fun w =>
          trace_const_of_empty_support I.c _ hsc (I.env w) (I.env 0#64)
      obtain ⟨Gs⟩ := binGate_of_nonconst I.c s hsc
      have hsng : (wireClass I.c (.gate s)).hasGuess = false := by
        rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
      have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasGuess Gs.wireClass_eq.symm).trans hsng)
      have hsub : ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ j, v = .gate j → j < s) → (wireClass I.c v).hasGuess = false →
          ∃ i : Fin 64, v = .input (Fin.castAdd _ i) := fun v hvlt hv =>
        (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
          have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
            Finset.mem_filter.mpr ⟨hjG, lt_trans (hvlt j hj) (hult s rfl)⟩
          exact lt_irrefl _ ((Finset.card_le_one.mp hprev_le1 j hjF s hsF) ▸ hvlt j hj)
      obtain ⟨i, hi⟩ := hsub Gs.lhs Gs.lhs_lt hl
      obtain ⟨j, hj⟩ := hsub Gs.rhs Gs.rhs_lt hr
      cases his : Gs.isXor
      · exact .and2 i j fun w => by
          rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_false, hi, hj, ← InvCircuit.tr,
            ← InvCircuit.tr, I.tr_obs, I.tr_obs]
      · exact .xor2 i j fun w => by
          rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_true, hi, hj, ← InvCircuit.tr,
            ← InvCircuit.tr, I.tr_obs, I.tr_obs]
  obtain ⟨G⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr'O]))
  have hbin : ∀ w : u64, boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
    (G.trace_eq (I.env w)).symm.trans (hval w)
  have hkillOne : ∀ {f : u64 → Bool},
      ((∃ i : Fin 64, ∀ w, f w = (I.obs w).getLsbD i.val) ∨ ObsDepth1 I.obs f) →
      (∀ w, f w = (w.getLsbD a.val ^^ w.getLsbD m.val)) → False := by
    intro f hf heq
    rcases hf with ⟨i, hi⟩ | hD
    · exact hbitConst i false fun w => by simpa [hi w] using heq w
    · cases hD with
      | const b hb => exact hnotConst b fun w => (hb w).symm.trans (heq w)
      | xor2 i j hij =>
        exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i j a m ha hm ham fun w =>
          (hij w).symm.trans (heq w)
      | and2 i j hij =>
        exact obs_and_ne_xor_highBits I.hobs i a m ham ha hm
          (fun w => (I.obs w).getLsbD j.val) fun w => (hij w).symm.trans (heq w)
  have hkillInput : ∀ (p : Fin 64) {f : u64 → Bool},
      ((∃ i : Fin 64, ∀ w, f w = (I.obs w).getLsbD i.val) ∨ ObsDepth1 I.obs f) →
      (∀ w, boolBin G.isXor ((I.obs w).getLsbD p.val) (f w) =
        (w.getLsbD a.val ^^ w.getLsbD m.val)) → False := by
    intro p f hf heq
    cases his : G.isXor
    · exact obs_and_ne_xor_highBits I.hobs p a m ham ha hm f fun w => by
        simpa [his, boolBin_false] using heq w
    · rcases hf with ⟨q, hq⟩ | hD
      · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by
          simpa [his, boolBin_true, hq w] using heq w
      · cases hD with
        | const b hb =>
          exact hbitConst p b fun w => by
            simpa [his, boolBin_true, hb w] using heq w
        | xor2 i j hij =>
          exact hxor3 p i j fun w => by
            have hw := heq w
            rw [his, boolBin_true, hij w] at hw
            rw [Bool.xor_assoc]; exact hw
        | and2 i j hij =>
          exact hxorBitAnd p i (fun w => (I.obs w).getLsbD j.val) fun w => by
            simpa [his, boolBin_true, hij w] using heq w
  rcases wire_cases_guessFree hl with ⟨p, hL⟩ | ⟨s, hL, hsG⟩
  · exact hkillInput p (hleaf G.rhs G.rhs_lt hr) fun w => by
      simpa [hL, I.tr_obs] using hbin w
  rcases wire_cases_guessFree hr with ⟨q, hR⟩ | ⟨s', hR, hs'G⟩
  · exact hkillInput q (hleaf G.lhs G.lhs_lt hl) fun w => by
      rw [boolBin_comm]; simpa [hR, I.tr_obs] using hbin w
  have hsF : s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
    Finset.mem_filter.mpr ⟨hsG, G.lhs_lt s hL⟩
  have hs'F : s' ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r') :=
    Finset.mem_filter.mpr ⟨hs'G, G.rhs_lt s' hR⟩
  obtain rfl : s = s' := Finset.card_le_one.mp hprev_le1 s hsF s' hs'F
  cases his : G.isXor
  · exact hkillOne (hleaf G.lhs G.lhs_lt hl) fun w => by
      simpa [his, hL, hR, boolBin_false, Bool.and_self] using hbin w
  · exact hnotConst false fun w => by
      simpa [his, hL, hR, boolBin_true, Bool.xor_self] using hbin w

/-! ### Case 2a: Covered (`O_g = 58`, `O_o + O_m = 6`, `rs.prod = 2 ^ 58`) -/

lemma covered_impossible (I : EvenParityInv) (h : Covered I.toInvCircuit) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hobsSub5 := h.obs_sub
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have h_mix_output_pos : 1 ≤ (outputsOf I.c .mix).card := by omega
  have hne : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (h_mix_output_pos.trans hmixle)
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  have hcov : (gatesOf I.c .guess).card = 0 →
      ∀ j : Fin (digitWidth I.rs),
        ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun hGg j => by
    have huniv : guessInIndices I.c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_guessInIndices I.c hinj hGg, hguessD, Fintype.card_fin])
    have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  have hNotObsHigh_of_obs5 : (outputsOf I.c .obs).card = 5 →
      ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 5 ≤ k.val := fun h5 k hk => by
    have heq : outputsOf I.c .obs = lowBits 5 := Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
    rw [heq, mem_lowBits] at hk; omega
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases h_earliestMix_isOutput : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := h_earliestMix_isOutput
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    dsimp only at huObs huGuess
    have haO : a ∉ outputsOf I.c .obs := fun h => by
      have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
    have hGuessSeed : (gatesOf I.c .guess).card = 0 →
        ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val :=
      fun hGg => by
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg
        obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth I.rs), uGuess = .input (Fin.natAdd 64 j) := by
          rcases wire_cases uGuess with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j, rfl⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr huGuess) (Finset.notMem_empty k)
        obtain ⟨m, hmS, hm⟩ := hcov hGg j
        exact ⟨m, hmS, (fun h => by rw [h, hm] at ha; cases ha),
          fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · by_cases hGg : (gatesOf I.c .guess).card = 0
      · obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (w.getLsbD m.val) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hval w)
        · exact obs_ne_xor_seedBits I.hobs i a m ham fun w => by
            rw [hval w, boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, I.tr_obs]
        by_cases hGc : (gatesOf I.c .const).card = 0
        · have hGg_le2 : (gatesOf I.c .guess).card ≤ 2 := by omega
          obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
            h.prod_eq (Finset.card_eq_zero.mp hGc) 2 hGg_le2 (by omega) uGuess huGuess
          by_cases hAllHigh : 5 ≤ a.val ∧ ∀ k ∈ S, 5 ≤ k.val
          · exact I.hobs.obs_bin_zeroOnLow_ne_highBit hAllHigh.1 isXor (fun w => I.tr w uGuess)
              S hScard hAllHigh.2 hZ hval
          · -- At least one bit in `insert a S` is < 5, so `(outputsOf .obs).card < 5`, forcing
            -- `(outputsOf .obs).card = 4`, `(outputsOf .mix).card = 2`, `(gatesOf .mix).card = 2`,
            -- `(gatesOf .guess).card = 1`, `(gatesOf .obs).card = 0`.
            have hobs_lt5 : (outputsOf I.c .obs).card < 5 := by
              by_contra hge5
              have h5 := hNotObsHigh_of_obs5 (by omega)
              apply hAllHigh
              refine ⟨h5 a haO, fun k hk => h5 k (fun h => by
                have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)⟩
            have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
            have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
            have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
            have hSo4 : (outputsOf I.c .obs).card = 4 := by omega
            have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
            -- Exactly one bit `b₀ < 5` is outside `outputsOf .obs`!
            have huniqLow : ∀ x y : Fin 64, x.val < 5 → y.val < 5 →
                x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → x = y := fun x y hx hy hxO hyO => by
              by_contra hxy
              have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hx
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hy
                · exact hobsSub5 hk
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
                Finset.card_insert_of_notMem hyO, h5card] at hcard
              omega
            have haNotS : a ∉ S := fun haS => by
              have := (mem_outputsOf.mp (hSsub haS)).symm.trans (ha ▸ mem_gatesOf.mp hmin.1); simp at this
            by_cases ha5 : 5 ≤ a.val
            · -- `a ≥ 5`, so some unique `b₀ ∈ S` has `b₀ < 5`, and all other `k ∈ S` have `5 ≤ k`!
              have hS_ex : ∃ b₀ ∈ S, b₀.val < 5 := by
                by_contra hno; push Not at hno; exact hAllHigh ⟨ha5, hno⟩
              obtain ⟨b₀, hb₀S, hb₀5⟩ := hS_ex
              have hrestHigh : ∀ p ∈ insert a (S.erase b₀), 5 ≤ p.val := fun p hp => by
                rcases Finset.mem_insert.mp hp with rfl | hp
                · exact ha5
                · obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
                  by_contra hlt
                  exact hpne (huniqLow p b₀ (by omega) hb₀5
                    (fun h => by have := (mem_outputsOf.mp (hSsub hpS)).symm.trans (mem_outputsOf.mp h); simp at this)
                    (fun h => by have := (mem_outputsOf.mp (hSsub hb₀S)).symm.trans (mem_outputsOf.mp h); simp at this))
              cases isXor
              · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
              · by_cases hi5 : i.val < 5
                · by_cases hib : i = b₀
                  · subst hib
                    have hw := hval (BitVec.twoPow 64 a.val)
                    have hZ0 : I.tr (BitVec.twoPow 64 a.val) uGuess = false := hZ _ fun k hk => by
                      rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
                    rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
                      twoPow_getLsbD a a, twoPow_getLsbD a i, decide_eq_true rfl,
                      decide_eq_false (fun heq => by subst heq; omega)] at hw
                    exact Bool.noConfusion hw
                  · have hw := hval (BitVec.twoPow 64 i.val)
                    have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
                      rw [twoPow_getLsbD, decide_eq_false]
                      intro heq; subst heq
                      exact hib (huniqLow k b₀ hi5 hb₀5
                        (fun h => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
                        (fun h => by have := (mem_outputsOf.mp (hSsub hb₀S)).symm.trans (mem_outputsOf.mp h); simp at this))
                    rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
                      twoPow_getLsbD i i, twoPow_getLsbD i a, decide_eq_true rfl,
                      decide_eq_false (fun heq => by subst heq; omega)] at hw
                    exact Bool.noConfusion hw
                · have hcard' : (insert a (S.erase b₀)).card ≤ 4 := by
                    have h1 := Finset.card_insert_le a (S.erase b₀)
                    have h2 := Finset.card_erase_lt_of_mem hb₀S
                    omega
                  obtain ⟨w, hwb₀, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true b₀ i
                    (insert a (S.erase b₀)) hb₀5 (by omega) hcard' hrestHigh
                  have hZ0 : I.tr w uGuess = false := hZ w fun k hk => by
                    by_cases hkb : k = b₀
                    · exact hkb ▸ hwb₀
                    · exact hwhi k (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkb, hk⟩))
                  have hw := hval w
                  rw [boolBin_true, hZ0, hiT, hwhi a (Finset.mem_insert_self a _)] at hw
                  exact Bool.noConfusion hw
            · -- `a < 5`, so `a` is the unique low bit outside `outputsOf .obs`, hence all `k ∈ S` have `5 ≤ k`!
              have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk => by
                by_contra hlt
                exact haNotS (huniqLow a k (by omega) (by omega) haO
                  (fun h => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this) ▸ hk)
              cases isXor
              · by_cases hia : i = a
                · subst hia
                  have hw := hval (BitVec.twoPow 64 i.val)
                  have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
                    rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
                  rw [boolBin_false, hZ0, Bool.and_false, twoPow_getLsbD i i, decide_eq_true rfl] at hw
                  exact Bool.noConfusion hw
                · by_cases hi5 : i.val < 5
                  · exact highBit_ne_bit_and hia (fun w => I.tr w uGuess) fun w => by
                      have hw := hval w
                      rw [boolBin_false, I.hobs.low_lt5 w i.val hi5] at hw
                      exact hw
                  · obtain ⟨w, hwa, _, hi0⟩ := I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i (by omega) le_rfl (by omega)
                    have hw := hval w
                    rw [boolBin_false, hwa, hi0, Bool.false_and] at hw
                    exact Bool.noConfusion hw
              · by_cases hia : i = a
                · -- `w[a] = obs[a] ^^ uGuess = w[a] ^^ uGuess`, so `uGuess` is identically `false`!
                  have huG0 : ∀ w : u64, I.tr w uGuess = false := fun w => by
                    have hw := hval w
                    rw [hia, boolBin_true, I.hobs.low_lt5 _ _ (by omega : a.val < 5)] at hw
                    exact (by decide : ∀ x y : Bool, x = (x ^^ y) → y = false) _ _ hw
                  -- So `uGuess` cannot be a direct guess input (those are surjective), hence it's the unique guess gate `r_g`,
                  -- and `r_g` is not an output, so all 58 guess outputs are direct inputs!
                  obtain ⟨r_g, hr_g⟩ : ∃ r_g, uGuess = .gate r_g := by
                    rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j_g, hj_g⟩ | ⟨r_g, hr_g⟩
                    · exfalso; have hwc : wireClass I.c uGuess = .guess := huGuess
                      rw [hp, wireClass_castAdd] at hwc; simp at hwc
                    · exfalso
                      -- `digit j_g` must take `true` since `digitBits` is surjective on `2^58`
                      -- Even simpler: `outputsOf .guess` has size 58, `gatesOf .guess` has size 1,
                      -- if `j_g ∈ J`, its output `m` has `w[m] = false` for all `w`, impossible!
                      -- If `j_g ∉ J`, `S_guess_local_clear` gave `digitBits` bijective (`Φ` bijective),
                      -- Wait: use `two_pow_outputsOf_guess_le` directly via `I.guess_eval_surjective`!
                      have hsurj := I.guess_eval_surjective
                      -- Actually `digitBits I.rs` has `I.rs.prod = 2 ^ (digitWidth I.rs)`,
                      -- so every `j_g` takes `true` for some `g` — wait, `I.guess` might not hit that `g` unless `g` is in `range I.guess`!
                      -- `I.guess` IS surjective onto `Fin I.rs.prod` because `F ∘ I.guess` is surjective and `F` is bijective!
                      have hD : digitWidth I.rs = (outputsOf I.c .guess).card := hguessD.symm
                      let F : Fin I.rs.prod → (outputsOf I.c .guess → Bool) := fun g k =>
                        I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val)
                      have hFbij : Function.Bijective F :=
                        (Fintype.bijective_iff_surjective_and_card F).mpr ⟨hsurj, by
                          rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
                            Fintype.card_coe, h.prod_eq]⟩
                      have hGsurj : Function.Surjective I.guess := fun g => by
                        let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
                          if hk : k ∈ outputsOf I.c .guess then F g ⟨k, hk⟩ else false
                        refine ⟨w, hFbij.1 (funext fun ⟨k, hk⟩ => ?_)⟩
                        have hnobs : (wireClass I.c (I.c.outputs k)).hasObs = false := by
                          rw [mem_outputsOf.mp hk]
                        have htr' := trace_indep_obs I.rs I.c (I.c.outputs k) hnobs (I.obs w) 0#64 (I.guess w)
                        change I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) = _
                        rw [← htr']
                        have hout := I.tr_output w k
                        dsimp only [InvCircuit.tr, InvCircuit.env] at hout
                        rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]
                      -- Now every `g` has `digitBits I.rs g j_g = false`, contradicting `2 ^ 58 = I.rs.prod`!
                      have hzero : ∀ g : Fin I.rs.prod, digitBits I.rs g j_g = false := fun g => by
                        obtain ⟨w, rfl⟩ := hGsurj g
                        have := huG0 w; rwa [hj_g, I.tr_guess] at this
                      have hsub : (Finset.univ.erase j_g : Finset (Fin (digitWidth I.rs))).card = digitWidth I.rs - 1 := by
                        rw [Finset.card_erase_of_mem (Finset.mem_univ j_g), Finset.card_univ, Fintype.card_fin]
                      -- `digitBits` is injective because `F` factors through it!
                      have hdigInj : Function.Injective (digitBits I.rs) := fun g₁ g₂ hdig =>
                        hFbij.1 (funext fun k => by simp only [F, inputWires, hdig])
                      have hdigBij : Function.Bijective (digitBits I.rs) :=
                        (Fintype.bijective_iff_injective_and_card (digitBits I.rs)).mpr ⟨hdigInj, by
                          rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
                            Fintype.card_fin]
                          exact h.prod_eq.trans (congrArg (2 ^ ·) hguessD)⟩
                      obtain ⟨g, hg⟩ := hdigBij.2 (fun _ => true)
                      have h1 := congrFun hg j_g
                      rw [hzero g] at h1; exact Bool.noConfusion h1
                    · exact ⟨r_g, hr_g⟩
                  -- Now `r_g` is identically `false`, so `r_g` is not an output, hence every guess output is a direct input!
                  have hr_g_not_out : ∀ k, I.c.outputs k ≠ .gate r_g := fun k hk =>
                    not_const_highBit k false fun w => by
                      rw [← I.tr_gate_of_output hk w, ← hr_g, huG0 w]
                  have hr_g_mem : r_g ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr_g ▸ huGuess)
                  have hcov' : ∀ j : Fin (digitWidth I.rs),
                      ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := by
                    have hJeq : (guessInIndices I.c).card = (outputsOf I.c .guess).card := by
                      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
                        fun j => .input (Fin.natAdd 64 j)
                      have hφ : Function.Injective φ := fun _ _ h =>
                        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
                      have himg : (guessInIndices I.c).image φ = (outputsOf I.c .guess).image I.c.outputs := by
                        ext x
                        simp only [guessInIndices, Finset.mem_image, Finset.mem_filter,
                          Finset.mem_univ, true_and]
                        constructor
                        · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩; exact ⟨k, hk, hkj⟩
                        · rintro ⟨k, hk, rfl⟩
                          rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨q, hq⟩
                          · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
                          · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
                          · have hqG : q ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)
                            have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q hqG r_g hr_g_mem
                            exact absurd (hqeq ▸ hq) (hr_g_not_out k)
                      calc (guessInIndices I.c).card
                          = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
                        _ = ((outputsOf I.c .guess).image I.c.outputs).card := congrArg Finset.card himg
                        _ = (outputsOf I.c .guess).card := Finset.card_image_of_injective _ hinj
                    have huniv : guessInIndices I.c = Finset.univ :=
                      Finset.eq_univ_of_card _ (by rw [hJeq, hguessD, Fintype.card_fin])
                    intro j
                    have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
                    exact (Finset.mem_filter.mp hj).2
                  -- Now pick the OTHER `.mix` output `b₁ ≠ a` (`5 ≤ b₁.val`) at gate `r₁ ≠ r₀`!
                  obtain ⟨b₁, hb₁S, hb₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
                  obtain ⟨r₁, hr₁M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
                  have hb₁5 : 5 ≤ b₁.val := by
                    by_contra hlt
                    exact hb₁ne (huniqLow b₁ a (by omega) (by omega)
                      (fun h => by have := (mem_outputsOf.mp hb₁S).symm.trans (mem_outputsOf.mp h); simp at this) haO)
                  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
                  have harg1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                      (∀ k, u = .gate k → k < r₁) →
                      (∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
                      (∀ w, I.tr w u = false) ∨
                      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b₁ ∧ ∀ w, I.tr w u = w.getLsbD m.val) := by
                    intro u hult
                    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
                    · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
                    · obtain ⟨m, hmS, hmo⟩ := hcov' j
                      have hm5 : 5 ≤ m.val := by
                        by_contra hlt
                        have hma : m = a := huniqLow m a (by omega) (by omega)
                          (fun h => by have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this) haO
                        rw [hma, ha] at hmo; cases hmo
                      exact Or.inr (Or.inr ⟨m, hm5, (fun h => by rw [h, hb₁] at hmo; cases hmo),
                        fun w => by rw [I.tr_guess, I.digit_of_output hmo w]⟩)
                    · have hqlt : q ≠ r₁ := (hult q rfl).ne
                      cases hqc : wireClass I.c (.gate q) with
                      | mk ho hg =>
                        cases ho <;> cases hg
                        · exact absurd (Finset.card_eq_zero.mp hGc ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
                        · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q (mem_gatesOf.mpr hqc) r_g hr_g_mem
                          exact Or.inr (Or.inl fun w => by rw [hqeq, ← hr_g, huG0 w])
                        · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
                        · have hqeq : q = r₀ := by
                            have hr01 : r₀ ≠ r₁ := fun h =>
                              hb₁ne (hinj (hb₁.trans (h.symm ▸ ha.symm)))
                            have hpair : gatesOf I.c .mix = {r₀, r₁} :=
                              (Finset.eq_of_subset_of_card_le
                                (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
                                (by rw [Finset.card_pair hr01, hGm2])).symm
                            have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) := hpair ▸ mem_gatesOf.mpr hqc
                            rcases Finset.mem_insert.mp hqM with rfl | hq1
                            · rfl
                            · exact absurd (Finset.mem_singleton.mp hq1) hqlt
                          exact Or.inl ⟨a, fun w => by
                            rw [hqeq, I.tr_gate_of_output ha w, I.hobs.low_lt5 _ _ (by omega : a.val < 5)]⟩
                  have hval1 : ∀ w, w.getLsbD b₁.val = boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) :=
                    fun w => (I.tr_gate_of_output hb₁ w).symm.trans (G₁.trace_eq (I.env w))
                  rcases harg1 G₁.lhs G₁.lhs_lt with ⟨p, hp⟩ | hL0 | ⟨m, hm5, hmb, hm⟩ <;>
                    rcases harg1 G₁.rhs G₁.rhs_lt with ⟨q, hq⟩ | hR0 | ⟨m', hm'5, hm'b, hm'⟩
                  · cases his : G₁.isXor
                    · exact I.hobs.obs_and_ne_highBit p b₁ hb₁5 (fun w => (I.obs w).getLsbD q.val) fun w => by
                        simpa [his, boolBin_false, hp w, hq w] using (hval1 w).symm
                    · exact I.hobs.obs_xor_obs_ne_highBit p q b₁ hb₁5 fun w => by
                        simpa [his, boolBin_true, hp w, hq w] using (hval1 w).symm
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hR0 w, Bool.and_false]
                    · exact affine1_ne_highBit I.hobs p b₁ false hb₁5 fun w => by
                        rw [hval1 w, his, boolBin_true, hp w, hR0 w]
                  · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm'5 G₁.isXor fun w => by
                      rw [hval1 w, hp w, hm' w]
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hL0 w, Bool.false_and]
                    · exact affine1_ne_highBit I.hobs q b₁ false hb₁5 fun w => by
                        rw [hval1 w, his, boolBin_true, hq w, hL0 w, Bool.false_xor, Bool.xor_false]
                  · exact not_const_highBit b₁ false fun w => by
                      rw [hval1 w, hL0 w, hR0 w]; cases G₁.isXor <;> rfl
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hL0 w, Bool.false_and]
                    · exact highBit_ne_boolBin_bits hm'b hm'b false fun w => by
                        rw [hval1 w, his, boolBin_true, boolBin_false, hL0 w, hm' w, Bool.false_xor, Bool.and_self]
                  · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm5 G₁.isXor fun w => by
                      rw [hval1 w, boolBin_comm, hq w, hm w]
                  · cases his : G₁.isXor
                    · exact not_const_highBit b₁ false fun w => by
                        rw [hval1 w, his, boolBin_false, hR0 w, Bool.and_false]
                    · exact highBit_ne_boolBin_bits hmb hmb false fun w => by
                        rw [hval1 w, his, boolBin_true, boolBin_false, hR0 w, hm w, Bool.xor_false, Bool.and_self]
                  · exact highBit_ne_boolBin_bits hmb hm'b G₁.isXor fun w => by
                      rw [hval1 w, hm w, hm' w]
                · by_cases hi5 : i.val < 5
                  · have hw := hval (BitVec.twoPow 64 i.val)
                    have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
                      rw [twoPow_getLsbD, decide_eq_false (fun heq => by have := hShigh k hk; subst heq; omega)]
                    rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
                      twoPow_getLsbD i i, twoPow_getLsbD i a, decide_eq_true rfl,
                      decide_eq_false (Ne.symm hia)] at hw
                    exact Bool.noConfusion hw
                  · obtain ⟨w, hwa, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i S
                      (by omega) (by omega) hScard hShigh
                    have hw := hval w
                    rw [boolBin_true, hZ w hwhi, hwa, hiT, Bool.xor_false] at hw
                    exact Bool.noConfusion hw
        · -- `G_c ≥ 1` and `G_g ≥ 1` and `G_m ≥ 1`, so `G_c = 1, G_g = 1, G_m = 1, G_o = 0`, `O_m = 1, O_o = 5`!
          have hGc1 : (gatesOf I.c .const).card = 1 := by omega
          have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
          have hGm1 : (gatesOf I.c .mix).card = 1 := by omega
          have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
          have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
          have h5 := hNotObsHigh_of_obs5 hSo5
          have ha5 : 5 ≤ a.val := h5 a haO
          have hGuessHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm =>
            h5 m (fun h => by have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h); simp at this)
          obtain ⟨r_c, hr_c⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .const).card)
          obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
          have hrc_val : ∀ w : u64, I.tr w (.gate r_c) = I.tr 0#64 (.gate r_c) := fun w =>
            trace_const_of_empty_support I.c _ (mem_gatesOf.mp hr_c) (I.env w) (I.env 0#64)
          cases isXor
          · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
          · -- `w[a] = obs[i] ^^ tr uGuess`
            -- Case split on whether `r_g` is an output `m ∈ outputsOf .guess`
            by_cases hrg_out : ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .gate r_g
            · obtain ⟨m, hmS, hmg⟩ := hrg_out
              have hm5 : 5 ≤ m.val := hGuessHigh m hmS
              rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
              · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
              · by_cases hjJ : j ∈ guessInIndices I.c
                · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hjJ).2
                  exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m' hm'S) true fun w => by
                    rw [hval w, I.tr_guess, I.digit_of_output hm' w]
                · -- `j ∉ J`, so `j` is the unique non-J guess index and must appear in `r_g`!
                  obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
                  have hJ_compl : ∀ j' : Fin (digitWidth I.rs), j' ∉ guessInIndices I.c → j' = j := by
                    have hJcard : (guessInIndices I.c).card = digitWidth I.rs - 1 := by
                      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
                        fun j => .input (Fin.natAdd 64 j)
                      have hφ : Function.Injective φ := fun _ _ h =>
                        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
                      have himg : (guessInIndices I.c).image φ = ((outputsOf I.c .guess).erase m).image I.c.outputs := by
                        ext x
                        simp only [guessInIndices, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
                          Finset.mem_univ, true_and]
                        constructor
                        · rintro ⟨j', ⟨k, hk, hkj⟩, rfl⟩
                          exact ⟨k, ⟨(fun h => by rw [h, hmg] at hkj; cases hkj), hk⟩, hkj⟩
                        · rintro ⟨k, ⟨hkm, hk⟩, rfl⟩
                          rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j', hj'⟩ | ⟨q, hq⟩
                          · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
                          · exact ⟨j', ⟨k, hk, hj'⟩, hj'.symm⟩
                          · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                              (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)) r_g hr_g
                            exact absurd (hinj (hq.trans (hqeq ▸ hmg.symm))) hkm
                      calc (guessInIndices I.c).card
                          = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
                        _ = (((outputsOf I.c .guess).erase m).image I.c.outputs).card := congrArg Finset.card himg
                        _ = ((outputsOf I.c .guess).erase m).card := Finset.card_image_of_injective _ hinj
                        _ = digitWidth I.rs - 1 := by rw [Finset.card_erase_of_mem hmS, hguessD]
                    intro j' hj'
                    exact Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
                      j' (Finset.mem_compl.mpr hj') j (Finset.mem_compl.mpr hjJ)
                  have hchild_g : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                      (∀ q, u = .gate q → q < r_g) → (wireClass I.c u).hasObs = false →
                      (u = .input (Fin.natAdd 64 j)) ∨
                      (∃ m' : Fin 64, 5 ≤ m'.val ∧ m' ≠ m ∧ ∀ w, I.tr w u = w.getLsbD m'.val) ∨
                      (∃ b : Bool, ∀ w, I.tr w u = b) := fun u hult huO => by
                    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨q, rfl⟩
                    · rw [wireClass_castAdd] at huO; cases huO
                    · by_cases hj'J : j' ∈ guessInIndices I.c
                      · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hj'J).2
                        exact Or.inr (Or.inl ⟨m', hGuessHigh m' hm'S,
                          (fun h => by rw [h, hmg] at hm'; cases hm'),
                          fun w => by rw [I.tr_guess, I.digit_of_output hm' w]⟩)
                      · exact Or.inl (by rw [hJ_compl j' hj'J])
                    · cases hqg : (wireClass I.c (.gate q)).hasGuess
                      · have hqeq : q = r_c := Finset.card_le_one.mp (le_of_eq hGc1) q
                          (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_c hr_c
                        exact Or.inr (Or.inr ⟨I.tr 0#64 (.gate r_c), fun w => by rw [hqeq, hrc_val w]⟩)
                      · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                          (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_g hr_g
                        exact absurd (hqeq ▸ hult q rfl) (lt_irrefl _)
                  have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
                    ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
                  have hm_val : ∀ w : u64, w.getLsbD m.val = boolBin Gg.isXor (I.tr w Gg.lhs) (I.tr w Gg.rhs) :=
                    fun w => (I.tr_gate_of_output hmg w).symm.trans (Gg.trace_eq (I.env w))
                  have hkill_j_const : ∀ (b : Bool),
                      (∀ w, w.getLsbD m.val = (I.digit w j ^^ b)) → False := fun b hb => by
                    obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip b ha5 hm5 i
                    have hw := hval w
                    have hmj := hb w
                    rw [I.tr_guess, boolBin_true] at hw
                    rw [hwa, hi] at hw; rw [hwm] at hmj
                    revert hw hmj; cases b <;> cases I.digit w j <;> simp
                  have hkill_j_seed : ∀ (m' : Fin 64), 5 ≤ m'.val →
                      (∀ w, w.getLsbD m.val = (I.digit w j ^^ w.getLsbD m'.val)) → False := fun m' hm'5 hjm => by
                    obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_true {a, m, m'} i
                      (by have := Finset.card_insert_le a {m, m'}; have := Finset.card_le_two (a := m) (b := m'); omega)
                      (fun p hp => by
                        rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact ha5
                        rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact hm5
                        · rw [Finset.mem_singleton.mp hp]; exact hm'5)
                    have hw := hval w
                    have hmj := hjm w
                    rw [I.tr_guess, boolBin_true, hi, hlow a (Finset.mem_insert_self a _)] at hw
                    rw [hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                      hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m')))] at hmj
                    revert hw hmj; cases I.digit w j <;> simp
                  have hkill_seed_const : ∀ (m' : Fin 64), m' ≠ m → ∀ (b : Bool),
                      (∀ w : u64, w.getLsbD m.val = boolBin Gg.isXor (w.getLsbD m'.val) b) → False :=
                    fun m' hm'm b heq => by
                      have h0 := heq 0#64
                      have h1 := heq (BitVec.twoPow 64 m.val)
                      simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_true,
                        decide_eq_false hm'm] at h0 h1
                      rw [← h0] at h1; exact Bool.noConfusion h1
                  rcases hchild_g Gg.lhs Gg.lhs_lt hlO with hL | ⟨m₁, hm₁5, hm₁m, hL⟩ | ⟨b₁, hL⟩ <;>
                    rcases hchild_g Gg.rhs Gg.rhs_lt hrO with hR | ⟨m₂, hm₂5, hm₂m, hR⟩ | ⟨b₂, hR⟩
                  · cases his : Gg.isXor
                    · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                        have hmj := hm_val w; rw [his, hL, hR, boolBin_false, Bool.and_self, I.tr_guess] at hmj
                        rw [hval w, I.tr_guess, ← hmj]
                    · exact not_const_highBit m false fun w => by
                        simpa [his, hL, hR, boolBin_true, Bool.xor_self] using hm_val w
                  · cases his : Gg.isXor
                    · exact highBit_ne_bit_and hm₂m (fun w => I.digit w j) fun w => by
                        simpa [his, hL, hR, boolBin_false, I.tr_guess, Bool.and_comm] using hm_val w
                    · exact hkill_j_seed m₂ hm₂5 fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess] using hm_val w
                  · cases his : Gg.isXor
                    · cases b₂
                      · exact not_const_highBit m false fun w => by
                          simpa [his, hR, boolBin_false] using hm_val w
                      · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                          have hmj := hm_val w; rw [his, hL, hR, boolBin_false, Bool.and_true, I.tr_guess] at hmj
                          rw [hval w, I.tr_guess, ← hmj]
                    · exact hkill_j_const b₂ fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess] using hm_val w
                  · cases his : Gg.isXor
                    · exact highBit_ne_bit_and hm₁m (fun w => I.digit w j) fun w => by
                        simpa [his, hL, hR, boolBin_false, I.tr_guess] using hm_val w
                    · exact hkill_j_seed m₁ hm₁5 fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess, Bool.xor_comm] using hm_val w
                  · exact highBit_ne_boolBin_bits hm₁m hm₂m Gg.isXor fun w => by
                      rw [hm_val w, hL w, hR w]
                  · exact hkill_seed_const m₁ hm₁m b₂ fun w => by rw [hm_val w, hL w, hR w]
                  · cases his : Gg.isXor
                    · cases b₁
                      · exact not_const_highBit m false fun w => by
                          simpa [his, hL, boolBin_false] using hm_val w
                      · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                          have hmj := hm_val w; rw [his, hL, hR, boolBin_false, Bool.true_and, I.tr_guess] at hmj
                          rw [hval w, I.tr_guess, ← hmj]
                    · exact hkill_j_const b₁ fun w => by
                        simpa [his, hL, hR, boolBin_true, I.tr_guess, Bool.xor_comm] using hm_val w
                  · exact hkill_seed_const m₂ hm₂m b₁ fun w => by
                      rw [hm_val w, hL w, hR w, boolBin_comm]
                  · exact not_const_highBit m (boolBin Gg.isXor b₁ b₂) fun w => by
                      rw [hm_val w, hL w, hR w]
              · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                  (mem_gatesOf.mpr huGuess) r_g hr_g
                exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
                  rw [hval w, hqeq, I.tr_gate_of_output hmg w]
            · -- `r_g` is NOT an output, so all 58 guess outputs are direct inputs!
              push Not at hrg_out
              have hcov' : ∀ j : Fin (digitWidth I.rs),
                  ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := by
                have hJeq : (guessInIndices I.c).card = (outputsOf I.c .guess).card := by
                  let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
                    fun j => .input (Fin.natAdd 64 j)
                  have hφ : Function.Injective φ := fun _ _ h =>
                    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
                  have himg : (guessInIndices I.c).image φ = (outputsOf I.c .guess).image I.c.outputs := by
                    ext x
                    simp only [guessInIndices, Finset.mem_image, Finset.mem_filter,
                      Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩; exact ⟨k, hk, hkj⟩
                    · rintro ⟨k, hk, rfl⟩
                      rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨q, hq⟩
                      · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
                      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
                      · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                          (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk)) r_g hr_g
                        exact absurd (hqeq ▸ hq) (hrg_out k hk)
                  calc (guessInIndices I.c).card
                      = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
                    _ = ((outputsOf I.c .guess).image I.c.outputs).card := congrArg Finset.card himg
                    _ = (outputsOf I.c .guess).card := Finset.card_image_of_injective _ hinj
                have huniv : guessInIndices I.c = Finset.univ :=
                  Finset.eq_univ_of_card _ (by rw [hJeq, hguessD, Fintype.card_fin])
                intro j
                have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
                exact (Finset.mem_filter.mp hj).2
              rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
              · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
              · obtain ⟨m, hmS, hmo⟩ := hcov' j
                exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m hmS) true fun w => by
                  rw [hval w, I.tr_guess, I.digit_of_output hmo w]
              · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q
                  (mem_gatesOf.mpr huGuess) r_g hr_g
                subst hqeq
                obtain ⟨Gg⟩ := binGate_of_nonconst I.c q (by simp [mem_gatesOf.mp hr_g])
                have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
                  ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
                have hchild_g : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, u = .gate k → k < q) → (wireClass I.c u).hasObs = false →
                    ∃ (S : Finset (Fin 64)) (b : Bool), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val) ∧
                      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → I.tr w u = b := fun u hult huO => by
                  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
                  · rw [wireClass_castAdd] at huO; cases huO
                  · obtain ⟨m, hmS, hmo⟩ := hcov' j
                    exact ⟨{m}, false, by simp, by simpa using hGuessHigh m hmS, fun w hw => by
                      rw [I.tr_guess, I.digit_of_output hmo w, hw m (Finset.mem_singleton_self m)]⟩
                  · cases hkg : (wireClass I.c (.gate k)).hasGuess
                    · have hkeq : k = r_c := Finset.card_le_one.mp (le_of_eq hGc1) k
                        (mem_gatesOf.mpr (WireClass.ext huO hkg)) r_c hr_c
                      exact ⟨∅, I.tr 0#64 (.gate r_c), by simp, by simp, fun w _ => by rw [hkeq, hrc_val w]⟩
                    · have hkeq : k = q := Finset.card_le_one.mp (le_of_eq hGg1) k
                        (mem_gatesOf.mpr (WireClass.ext huO hkg)) q hr_g
                      exact absurd (hkeq ▸ hult k rfl) (lt_irrefl _)
                obtain ⟨S₁, b₁, hS₁c, hS₁h, hS₁⟩ := hchild_g Gg.lhs Gg.lhs_lt hlO
                obtain ⟨S₂, b₂, hS₂c, hS₂h, hS₂⟩ := hchild_g Gg.rhs Gg.rhs_lt hrO
                let S := insert a (S₁ ∪ S₂)
                have hSc : S.card ≤ 3 := by
                  show (insert a (S₁ ∪ S₂)).card ≤ 3
                  have h1 := Finset.card_insert_le a (S₁ ∪ S₂)
                  have h2 := Finset.card_union_le S₁ S₂
                  omega
                have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => by
                  rcases Finset.mem_insert.mp hp with rfl | hp
                  · exact ha5
                  rcases Finset.mem_union.mp hp with hp | hp
                  · exact hS₁h p hp
                  · exact hS₂h p hp
                cases hb : boolBin Gg.isXor b₁ b₂
                · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_true S i (by omega) hSh
                  have hw := hval w
                  rw [boolBin_true, hlow a (Finset.mem_insert_self a _), hi,
                    InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
                    hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
                    hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))),
                    hb] at hw
                  exact Bool.noConfusion hw
                · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_false S i hSc hSh
                  have hw := hval w
                  rw [boolBin_true, hlow a (Finset.mem_insert_self a _), hi,
                    InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
                    hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
                    hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))),
                    hb] at hw
                  exact Bool.noConfusion hw
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · -- `uObs = .gate r'` (`r' ∈ gatesOf I.c .obs`)
      have hr'O : r' ∈ gatesOf I.c .obs := mem_gatesOf.mpr huObs
      have hGo_pos : 1 ≤ (gatesOf I.c .obs).card := Finset.card_pos.mpr ⟨r', hr'O⟩
      have hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2 := by omega
      by_cases hGg : (gatesOf I.c .guess).card = 0
      · have hSo5 : (outputsOf I.c .obs).card = 5 ∨ (outputsOf I.c .obs).card = 4 := by omega
        -- Actually if `O_o = 4`, then `O_m = 2`, so `G_m = 2, G_o = 1, G_c = G_g = 0`!
        -- Wait: handle `5 ≤ a ∧ 5 ≤ m` vs `a < 5 ∨ m < 5`?
        -- If `O_o = 5`, `a, m ≥ 5`! What if `O_o = 4` (`G_m = 2, G_o = 1, G_c = 0, G_g = 0`)?
        -- Then `r'` is a single obs gate (`obs[p] ^^ obs[q]` or `obs[p] && obs[q]`), and `a` or `m` could be `< 5`.
        -- Actually `w[a] ^^ w[m] = tr r'` with `r'` depth 1 (`obs[p] ^^ obs[q]` or `obs[p] && obs[q]`) is impossible for ALL `a ≠ m`!
        obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hmain : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (w.getLsbD m.val) := fun w => by
          rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate r')) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hmain w)
        · have hxor_eq : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
            have hw := hmain w; rw [boolBin_true] at hw
            rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          by_cases hboth5 : 5 ≤ a.val ∧ 5 ≤ m.val
          · exact obsGate_le2_ne_xor_highSeedBits I hr'O hSmall hboth5.1 hboth5.2 ham hxor_eq
          · have hSo_lt5 : (outputsOf I.c .obs).card < 5 := by
              by_contra hge5
              have h5 := hNotObsHigh_of_obs5 (by omega)
              exact hboth5 ⟨h5 a haO, h5 m (fun h => by
                have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this)⟩
            have hGo1 : (gatesOf I.c .obs).card = 1 := by omega
            have hGc0 : (gatesOf I.c .const).card = 0 := by omega
            have hSo4 : (outputsOf I.c .obs).card = 4 := by omega
            -- And ONLY ONE of `a, m` can be `< 5` (since `outputsOf .obs ⊆ lowBits 5` has card 4)!
            have hnotBothLow : 5 ≤ a.val ∨ 5 ≤ m.val := by
              by_contra hcon; push Not at hcon
              have hmO : m ∉ outputsOf I.c .obs := fun h => by
                have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
              have hsub : insert a (insert m (outputsOf I.c .obs)) ⊆ lowBits 5 := by
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hcon.1
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact mem_lowBits.mpr hcon.2
                · exact hobsSub5 hk
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩),
                Finset.card_insert_of_notMem hmO, h5card] at hcard
              omega
            obtain ⟨Gr'⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
            have ⟨hl', hr''⟩ := Bool.or_eq_false_iff.mp
              ((congrArg WireClass.hasGuess Gr'.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr'O]))
            have hleaf' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
                ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hult hu =>
              (wire_cases_guessFree hu).resolve_right fun ⟨k, hk, hkG⟩ => by
                rcases Finset.mem_union.mp hkG with hkC | hkO
                · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ hkC) (Finset.notMem_empty k)
                · exact lt_irrefl _ ((Finset.card_le_one.mp (le_of_eq hGo1) k hkO r' hr'O) ▸ hult k hk)
            obtain ⟨p, hp⟩ := hleaf' Gr'.lhs Gr'.lhs_lt hl'
            obtain ⟨q, hq⟩ := hleaf' Gr'.rhs Gr'.rhs_lt hr''
            have hkill_lo_hi : ∀ (lo hi : Fin 64), lo.val < 5 → 5 ≤ hi.val →
                (∀ w : u64, boolBin Gr'.isXor ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) =
                  (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False := fun lo hi hlo hhi heq => by
              cases his : Gr'.isXor
              · -- `obs[p] && obs[q] = w[lo] ^^ w[hi]` -> use `hiBit_ne_obs_and_zero` or `obs_and_ne_highBit`!
                -- Wait: `w[hi] = w[lo] ^^ (obs[p] && obs[q]) = obs[lo] ^^ (obs[p] && obs[q])`!
                exact obs_xor_and_ne_highBit I.hobs false lo p hi hhi (fun w => (I.obs w).getLsbD q.val) fun w => by
                  have hw := heq w
                  rw [his, boolBin_false] at hw
                  rw [Bool.xor_false, I.hobs.low_lt5 _ _ hlo, hw]
                  exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _
              · exact affine3_ne_highBit I.hobs lo p q hi false hhi fun w => by
                  have hw := heq w
                  rw [his, boolBin_true] at hw
                  rw [Bool.xor_false, I.hobs.low_lt5 _ _ hlo, Bool.xor_assoc, hw]
                  exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _
            have hbin' : ∀ w, boolBin Gr'.isXor ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) =
                (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
              rw [← I.tr_obs w p, ← I.tr_obs w q, ← hp, ← hq, InvCircuit.tr, InvCircuit.tr,
                ← Gr'.trace_eq, ← InvCircuit.tr, hxor_eq w]
            rcases hnotBothLow with ha5 | hm5
            · exact hkill_lo_hi m a (by omega) ha5 fun w => by rw [hbin' w, Bool.xor_comm]
            · exact hkill_lo_hi a m (by omega) hm5 hbin'
      · -- `G_g ≥ 1` and `G_o ≥ 1` and `G_m ≥ 1`, so `G_g = 1, G_o = 1, G_m = 1, G_c = 0, O_m = 1, O_o = 5`!
        have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
        have hGo1 : (gatesOf I.c .obs).card = 1 := by omega
        have hGc0 : (gatesOf I.c .const).card = 0 := by omega
        have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
        have h5 := hNotObsHigh_of_obs5 hSo5
        have ha5 : 5 ≤ a.val := h5 a haO
        obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
          h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl uGuess huGuess
        have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk =>
          h5 k (fun h => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
        obtain ⟨Gr'⟩ := binGate_of_nonconst I.c r' (by simp [mem_gatesOf.mp hr'O])
        have ⟨hl', hr''⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasGuess Gr'.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr'O]))
        have hleaf' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k, u = .gate k → k < r') → (wireClass I.c u).hasGuess = false →
            ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hult hu =>
          (wire_cases_guessFree hu).resolve_right fun ⟨k, hk, hkG⟩ => by
            rcases Finset.mem_union.mp hkG with hkC | hkO
            · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ hkC) (Finset.notMem_empty k)
            · exact lt_irrefl _ ((Finset.card_le_one.mp (le_of_eq hGo1) k hkO r' hr'O) ▸ hult k hk)
        obtain ⟨p, hp⟩ := hleaf' Gr'.lhs Gr'.lhs_lt hl'
        obtain ⟨q, hq⟩ := hleaf' Gr'.rhs Gr'.rhs_lt hr''
        have hval : ∀ w : u64, w.getLsbD a.val =
            boolBin isXor (boolBin Gr'.isXor ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val))
              (I.tr w uGuess) := fun w => by
          rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, Gr'.trace_eq, hp, hq,
            ← InvCircuit.tr, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
        cases isXor
        · cases his' : Gr'.isXor
          · exact I.hobs.obs_and_ne_highBit p a ha5
              (fun w => (I.obs w).getLsbD q.val && I.tr w uGuess) fun w => by
                simpa [his', boolBin_false, Bool.and_assoc] using (hval w).symm
          · exact obs_xor_obs_and_ne_highBit I.hobs p q a ha5 (fun w => I.tr w uGuess) fun w => by
              simpa [his', boolBin_false, boolBin_true] using (hval w).symm
        · have hS'card : (insert a S).card ≤ 3 := (Finset.card_insert_le a S).trans (by omega)
          have hS'high : ∀ k ∈ insert a S, 5 ≤ k.val := fun k hk => by
            rcases Finset.mem_insert.mp hk with rfl | hk
            · exact ha5
            · exact hShigh k hk
          cases his' : Gr'.isXor
          · obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and (insert a S) p q hS'card hS'high
            have hw := hval w
            rw [his', boolBin_true, boolBin_false, hp1, hq1,
              hZ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
              hlow a (Finset.mem_insert_self a S)] at hw
            exact Bool.noConfusion hw
          · by_cases hpq : p = q
            · subst hpq
              have hw := hval (BitVec.twoPow 64 a.val)
              have haNotS : a ∉ S := fun haS => by
                have := (mem_outputsOf.mp (hSsub haS)).symm.trans (ha ▸ mem_gatesOf.mp hmin.1); simp at this
              have hZ0 : I.tr (BitVec.twoPow 64 a.val) uGuess = false := hZ _ fun k hk => by
                rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
              rw [his', boolBin_true, boolBin_true, Bool.xor_self, hZ0, Bool.xor_false,
                twoPow_getLsbD a a, decide_eq_true rfl] at hw
              exact Bool.noConfusion hw
            · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor (insert a S) p q hS'card hS'high hpq
              have hw := hval w
              rw [his', boolBin_true, hZ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
                hlow a (Finset.mem_insert_self a S), Bool.xor_false] at hw
              exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
  · -- `r₀` is NOT an output (`O_m + 1 ≤ G_m`, so `G_m ∈ {2, 3}`)
    push Not at h_earliestMix_isOutput
    have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
      (Finset.singleton_subset_iff.mpr hmin.1)
      (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact h_earliestMix_isOutput k)
    rw [Finset.card_singleton] at h1
    by_cases hGm3 : (gatesOf I.c .mix).card = 3
    · -- All 3 gates are `.mix`, `G_c = G_o = G_g = 0`, `O_m ≤ 2`, so `O_o ≥ 4`!
      have hsize3 : I.c.size = 3 := by omega
      have huniv : gatesOf I.c .mix = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
      have hGguess : (gatesOf I.c .guess).card = 0 := by omega
      have hr₀0 : r₀.val = 0 := by
        have hle : r₀.val ≤ 0 :=
          hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
        omega
      let r₁ : Fin I.c.size := ⟨1, by omega⟩
      have hne01 : r₀ ≠ r₁ := fun h => by
        have := congrArg Fin.val h; simp only [r₁] at this; omega
      by_cases hr₁out : ∃ a, I.c.outputs a = .gate r₁
      · obtain ⟨a, ha⟩ := hr₁out
        have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
        obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
        have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
          rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
        obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
          gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
        have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
          (I.tr_gate_of_output ha w).symm.trans (htr (I.env w))
        obtain ⟨m₀, hm₀S, hm₀o⟩ := hcov hGguess j₀
        have hm₀a : m₀ ≠ a := fun h => by rw [h, ha] at hm₀o; cases hm₀o
        have hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val := I.digit_of_output hm₀o
        -- Notice `O_o ≥ 4`, so at most ONE bit `< 5` is outside `outputsOf .obs`!
        have hSo_ge4 : 4 ≤ (outputsOf I.c .obs).card := by omega
        have hnotBothLow : ∀ x y : Fin 64, x ≠ y →
            x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → 5 ≤ x.val ∨ 5 ≤ y.val :=
          fun x y hxy hxO hyO => by
            by_contra hcon; push Not at hcon
            have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.1
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.2
              · exact hobsSub5 hk
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
              Finset.card_insert_of_notMem hyO, h5card] at hcard
            omega
        have haO : a ∉ outputsOf I.c .obs := fun h => by
          have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hr₁mix] at this; simp at this
        have hm₀O : m₀ ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hm₀S).symm.trans (mem_outputsOf.mp h); simp at this
        cases isXor with
        | false =>
          cases hshape with
          | gateGate =>
            cases isXor₀
            · exact highBit_ne_bit_and hm₀a (fun w => (I.obs w).getLsbD i₀.val) fun w => by
                simpa [boolBin_false, Bool.and_self, hg0, hm₀, Bool.and_comm] using hval w
            · exact obs_ne_xor_seedBits I.hobs i₀ a m₀ hm₀a.symm fun w => by
                have hw := hval w
                rw [boolBin_false, Bool.and_self, hg0, boolBin_true, hm₀] at hw
                rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          | gateObs i =>
            by_cases ha5 : 5 ≤ a.val
            · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [boolBin_false, I.tr_obs, Bool.and_comm] using (hval w).symm
            · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
              by_cases hi5 : i.val < 5
              · by_cases hia : i = a
                · subst hia
                  cases isXor₀
                  · exact highBit_ne_bit_and hm₀a
                      (fun w => (I.obs w).getLsbD i₀.val && (I.obs w).getLsbD i.val) fun w => by
                        have hw := hval w
                        simp only [boolBin_false, hg0, hm₀, I.tr_obs] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
                  · by_cases hi₀5 : i₀.val < 5
                    · by_cases hi₀a : i₀ = i
                      · subst i₀
                        have hw := hval (BitVec.twoPow 64 i.val ||| BitVec.twoPow 64 m₀.val)
                        simp only [boolBin_false, boolBin_true, hg0, hm₀, I.tr_obs,
                          I.hobs.low_lt5 _ _ hi5, BitVec.getLsbD_or, twoPow_getLsbD, decide_true,
                          decide_eq_false hm₀a.symm, Bool.or_false, Bool.or_true,
                          Bool.xor_self, Bool.false_and] at hw
                        exact Bool.noConfusion hw
                      · have hw := hval (BitVec.twoPow 64 i.val)
                        simp only [boolBin_false, boolBin_true, hg0, hm₀, I.tr_obs,
                          I.hobs.low_lt5 _ _ hi5, I.hobs.low_lt5 _ _ hi₀5, twoPow_getLsbD,
                          decide_true, decide_eq_false hi₀a, decide_eq_false hm₀a,
                          Bool.xor_false, Bool.false_and] at hw
                        exact Bool.noConfusion hw
                    · obtain ⟨w, hwa, hwm, hi₀0⟩ :=
                        I.hobs.lowBit_one_hiObs_false i m₀ i₀ hi5 hm₀5 (by omega)
                      have hw := hval w
                      rw [boolBin_false, hg0, boolBin_true, hm₀, I.tr_obs, hwa, hwm, hi₀0] at hw
                      exact Bool.noConfusion hw
                · exact highBit_ne_bit_and hia (fun w => I.tr w (.gate r₀)) fun w => by
                    have hw := hval w
                    rw [boolBin_false, I.tr_obs, I.hobs.low_lt5 w i.val hi5, Bool.and_comm] at hw
                    exact hw
              · obtain ⟨w, hwa, _, hi0⟩ :=
                  I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i (by omega) le_rfl (by omega)
                have hw := hval w
                rw [boolBin_false, I.tr_obs, hwa, hi0, Bool.and_false] at hw
                exact Bool.noConfusion hw
          | gateGuess j =>
            obtain ⟨m, _, hmo⟩ := hcov hGguess j
            have hma : m ≠ a := fun h => by rw [h, ha] at hmo; cases hmo
            exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
              simpa [boolBin_false, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
          | obsGuess i j =>
            obtain ⟨m, _, hmo⟩ := hcov hGguess j
            have hma : m ≠ a := fun h => by rw [h, ha] at hmo; cases hmo
            exact highBit_ne_bit_and hma (fun w => (I.obs w).getLsbD i.val) fun w => by
              simpa [boolBin_false, I.tr_obs, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
        | true =>
          cases hshape with
          | gateGate =>
            have hw := hval (BitVec.twoPow 64 a.val)
            simp only [boolBin_true, Bool.xor_self, twoPow_getLsbD, decide_true] at hw
            exact Bool.noConfusion hw
          | gateObs i =>
            cases isXor₀
            · by_cases ha5 : 5 ≤ a.val
              · by_cases hm₀5 : 5 ≤ m₀.val
                · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha5 hm₀5 i
                  have hw := hval w
                  simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
                    Bool.and_false, Bool.false_xor] at hw
                  exact Bool.noConfusion hw
                · exact obs_xor_and_ne_highBit I.hobs false i i₀ a ha5 (fun w => w.getLsbD m₀.val) fun w => by
                    rw [hval w, boolBin_true, hg0, boolBin_false, hm₀, I.tr_obs, Bool.xor_false, Bool.xor_comm]
              · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                by_cases hi5 : i.val < 5
                · by_cases hia : i = a
                  · subst hia
                    obtain ⟨w, hwm, hi₀1⟩ := I.hobs.highBit_one_obs_true hm₀5 i₀
                    have hw := hval w
                    simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs,
                      I.hobs.low_lt5 _ _ hi5, hwm, hi₀1, Bool.and_true] at hw
                    exact (by decide : ∀ x : Bool, x = (true ^^ x) → False) _ hw
                  · have hw := hval (BitVec.twoPow 64 i.val)
                    have hne_m0i : m₀ ≠ i := fun h => by subst h; omega
                    simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs,
                      I.hobs.low_lt5 _ _ hi5, twoPow_getLsbD, decide_true,
                      decide_eq_false (Ne.symm hia), decide_eq_false hne_m0i,
                      Bool.and_false, Bool.false_xor] at hw
                    exact Bool.noConfusion hw
                · obtain ⟨w, hwa, hwhi, hi1⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i {m₀}
                    (by omega) (by omega) (by simp) (by simpa using hm₀5)
                  have hw := hval w
                  simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs, hwa,
                    hwhi m₀ (Finset.mem_singleton_self m₀), hi1, Bool.and_false, Bool.false_xor] at hw
                  exact Bool.noConfusion hw
            · by_cases ha5 : 5 ≤ a.val
              · by_cases hm₀5 : 5 ≤ m₀.val
                · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                    have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                    rw [hw]; cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                      cases w.getLsbD m₀.val <;> rfl
                · exact affine3_ne_highBit I.hobs i₀ i m₀ a false ha5 fun w => by
                    have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                    rw [hw, Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : m₀.val < 5)]
                    cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                      cases w.getLsbD m₀.val <;> rfl
              · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                exact affine3_ne_highBit I.hobs i₀ i a m₀ false hm₀5 fun w => by
                  have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                  rw [Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : a.val < 5), hw]
                  cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                    cases w.getLsbD m₀.val <;> rfl
          | gateGuess j =>
            obtain ⟨m', hm'S, hm'o⟩ := hcov hGguess j
            have hm'a : m' ≠ a := fun h => by rw [h, ha] at hm'o; cases hm'o
            have hm' : ∀ w : u64, I.digit w j = w.getLsbD m'.val := I.digit_of_output hm'o
            cases isXor₀
            · have hw := hval (BitVec.twoPow 64 a.val)
              simp only [hg0, I.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD,
                decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
                Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · by_cases hm₀m' : m₀ = m'
              · subst hm₀m'
                have hwa_obs : ∀ w : u64, w.getLsbD a.val = (I.obs w).getLsbD i₀.val := fun w => by
                  have hw := hval w
                  simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm', Bool.xor_assoc,
                    Bool.xor_self, Bool.xor_false] at hw
                  exact hw
                by_cases ha5 : 5 ≤ a.val
                · exact affine1_ne_highBit I.hobs i₀ a false ha5 fun w => by
                    rw [hwa_obs w, Bool.xor_false]
                · by_cases hi₀a : i₀ = a
                  · subst i₀
                    -- `a < 5` is outside `outputsOf .obs`, so `O_o = 4, O_m = 2`,
                    -- hence `r₂` is the second `.mix` output `b₁ ≥ 5` (`b₁ ≠ a`)!
                    have hSo4 : (outputsOf I.c .obs).card = 4 := by
                      by_contra hne4
                      have h5 := hNotObsHigh_of_obs5 (by omega)
                      exact ha5 (h5 a haO)
                    have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
                    obtain ⟨b₁, hb₁S, hb₁a⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
                    obtain ⟨r₂, hr₂M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
                    have hb₁O : b₁ ∉ outputsOf I.c .obs := fun h => by
                      have := (mem_outputsOf.mp hb₁S).symm.trans (mem_outputsOf.mp h); simp at this
                    have hb₁5 : 5 ≤ b₁.val := (hnotBothLow a b₁ hb₁a.symm haO hb₁O).resolve_left ha5
                    have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                    have hm₀b₁ : m₀ ≠ b₁ := fun h => by rw [h, hb₁] at hm₀o; cases hm₀o
                    obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp hr₂M])
                    have hval2 : ∀ w, w.getLsbD b₁.val =
                        boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
                      (I.tr_gate_of_output hb₁ w).symm.trans (G₂.trace_eq (I.env w))
                    have harg2 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                        (∀ k, u = .gate k → k < r₂) →
                        (∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
                        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b₁ ∧ ∀ w, I.tr w u = w.getLsbD m.val) ∨
                        (∀ w, I.tr w u = ((I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val)) := by
                      intro u hult
                      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j₂, rfl⟩ | ⟨q, rfl⟩
                      · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
                      · obtain ⟨m, hmS, hmo⟩ := hcov hGguess j₂
                        have hmO : m ∉ outputsOf I.c .obs := fun h => by
                          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
                        have hma : m ≠ a := fun h => by rw [h, ha] at hmo; cases hmo
                        have hm5 : 5 ≤ m.val := (hnotBothLow a m hma.symm haO hmO).resolve_left ha5
                        exact Or.inr (Or.inl ⟨m, hm5, (fun h => by rw [h, hb₁] at hmo; cases hmo),
                          fun w => by rw [I.tr_guess, I.digit_of_output hmo w]⟩)
                      · have hqlt : q.val < r₂.val := hult q rfl
                        have hr₂2 : r₂.val = 2 := by
                          have hne0 : r₂ ≠ r₀ := fun h => h_earliestMix_isOutput b₁ (h ▸ hb₁)
                          have hne1 : r₂ ≠ r₁ := fun h => hb₁a (hinj (hb₁.trans (h ▸ ha.symm)))
                          have hr2lt : r₂.val < 3 := by omega
                          have : r₁.val = 1 := rfl
                          omega
                        have hq01 : q = r₀ ∨ q = r₁ := by
                          rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h1
                          · exact Or.inl (Fin.ext (by omega))
                          · exact Or.inr (Fin.ext (by simp [r₁, h1]))
                        rcases hq01 with rfl | rfl
                        · exact Or.inr (Or.inr fun w => by rw [hg0, boolBin_true, hm₀])
                        · exact Or.inl ⟨a, fun w => by rw [I.tr_gate_of_output ha w, hwa_obs w]⟩
                    have hkill_r0_obs : ∀ (p : Fin 64),
                        (∀ w, w.getLsbD b₁.val = boolBin G₂.isXor
                          ((I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) ((I.obs w).getLsbD p.val)) →
                        False := fun p heq => by
                      cases his : G₂.isXor
                      · exact I.hobs.obs_and_ne_highBit p b₁ hb₁5
                          (fun w => (I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) fun w => by
                            simpa [his, boolBin_false, Bool.and_comm] using (heq w).symm
                      · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits a p b₁ m₀ hb₁5 hm₀5 hm₀b₁.symm fun w => by
                          have hw := heq w; rw [his, boolBin_true] at hw
                          rw [hw]
                          exact (by decide : ∀ x y z : Bool, (x ^^ z) = (((x ^^ y) ^^ z) ^^ y)) _ _ _
                    have hkill_r0_seed : ∀ (m : Fin 64), 5 ≤ m.val → m ≠ b₁ →
                        (∀ w, w.getLsbD b₁.val = boolBin G₂.isXor
                          ((I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) (w.getLsbD m.val)) →
                        False := fun m hm5 hmb heq => by
                      cases his : G₂.isXor
                      · exact highBit_ne_bit_and hmb
                          (fun w => (I.obs w).getLsbD a.val ^^ w.getLsbD m₀.val) fun w => by
                            simpa [his, boolBin_false, Bool.and_comm] using heq w
                      · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {b₁, m₀, m} a
                          (by have := Finset.card_insert_le b₁ {m₀, m}; have := Finset.card_le_two (a := m₀) (b := m); omega)
                          (fun p hp => by
                            rcases Finset.mem_insert.mp hp with rfl | hp
                            · exact hb₁5
                            rcases Finset.mem_insert.mp hp with rfl | hp
                            · exact hm₀5
                            · rw [Finset.mem_singleton.mp hp]; exact hm5)
                        have hw := heq w
                        rw [his, boolBin_true, hlow b₁ (Finset.mem_insert_self b₁ _),
                          hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
                          hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))),
                          hi₀] at hw
                        exact Bool.noConfusion hw
                    rcases harg2 G₂.lhs G₂.lhs_lt with ⟨p, hL⟩ | ⟨m, hm5, hmb, hL⟩ | hL <;>
                      rcases harg2 G₂.rhs G₂.rhs_lt with ⟨q, hR⟩ | ⟨m', hm'5, hm'b, hR⟩ | hR
                    · cases his : G₂.isXor
                      · exact I.hobs.obs_and_ne_highBit p b₁ hb₁5 (fun w => (I.obs w).getLsbD q.val) fun w => by
                          simpa [his, boolBin_false, hL w, hR w] using (hval2 w).symm
                      · exact I.hobs.obs_xor_obs_ne_highBit p q b₁ hb₁5 fun w => by
                          simpa [his, boolBin_true, hL w, hR w] using (hval2 w).symm
                    · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm'5 G₂.isXor fun w => by
                        rw [hval2 w, hL w, hR w]
                    · exact hkill_r0_obs p fun w => by rw [hval2 w, boolBin_comm, hL w, hR w]
                    · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm5 G₂.isXor fun w => by
                        rw [hval2 w, boolBin_comm, hL w, hR w]
                    · exact highBit_ne_boolBin_bits hmb hm'b G₂.isXor fun w => by
                        rw [hval2 w, hL w, hR w]
                    · exact hkill_r0_seed m hm5 hmb fun w => by rw [hval2 w, boolBin_comm, hL w, hR w]
                    · exact hkill_r0_obs q fun w => by rw [hval2 w, hL w, hR w]
                    · exact hkill_r0_seed m' hm'5 hm'b fun w => by rw [hval2 w, hL w, hR w]
                    · cases his : G₂.isXor
                      · exact I.hobs.obs_bin_seedBit_impossible hb₁5 hm₀5 true fun w => by
                          rw [boolBin_true]; simpa [his, boolBin_false, Bool.and_self, hL w, hR w] using hval2 w
                      · exact not_const_highBit b₁ false fun w => by
                          simpa [his, boolBin_true, Bool.xor_self, hL w, hR w] using hval2 w
                  · by_cases hi₀5 : i₀.val < 5
                    · have hw := hwa_obs (BitVec.twoPow 64 a.val)
                      simp only [I.hobs.low_lt5 _ _ hi₀5, twoPow_getLsbD,
                        decide_true, decide_eq_false hi₀a] at hw
                      exact Bool.noConfusion hw
                    · obtain ⟨w, hwa, _, hi₀T⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i₀ ∅
                        (by omega) (by omega) (by simp) (by simp)
                      have hw := hwa_obs w; rw [hwa, hi₀T] at hw; exact Bool.noConfusion hw
              · have hm'O : m' ∉ outputsOf I.c .obs := fun h => by
                  have := (mem_outputsOf.mp hm'S).symm.trans (mem_outputsOf.mp h); simp at this
                by_cases h3high : 5 ≤ a.val ∧ 5 ≤ m₀.val ∧ 5 ≤ m'.val
                · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
                    (by have := Finset.card_insert_le a {m₀, m'}; have := Finset.card_le_two (a := m₀) (b := m'); omega)
                    (fun p hp => by
                      rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact h3high.1
                      rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact h3high.2.1
                      · rw [Finset.mem_singleton.mp hp]; exact h3high.2.2)
                  have hw := hval w
                  simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm',
                    hlow a (Finset.mem_insert_self a _),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
                    hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))),
                    hi₀, Bool.xor_false] at hw
                  exact Bool.noConfusion hw
                · have hkill_1lo_2hi : ∀ (lo hi₁ hi₂ : Fin 64), lo.val < 5 → 5 ≤ hi₁.val →
                      5 ≤ hi₂.val → hi₁ ≠ hi₂ →
                      (∀ w, (I.obs w).getLsbD i₀.val =
                        (w.getLsbD lo.val ^^ w.getLsbD hi₁.val ^^ w.getLsbD hi₂.val)) → False :=
                    fun lo hi₁ hi₂ hlo h1 h2 h12 heq =>
                      I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ lo hi₁ hi₂ h1 h2 h12 fun w => by
                        rw [heq w, I.hobs.low_lt5 _ _ hlo]
                        exact (by decide : ∀ x y z : Bool, ((x ^^ y ^^ z) ^^ x) = (y ^^ z)) _ _ _
                  have hrew : ∀ w, (I.obs w).getLsbD i₀.val =
                      (w.getLsbD a.val ^^ w.getLsbD m₀.val ^^ w.getLsbD m'.val) := fun w => by
                    have hw := hval w; simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm'] at hw
                    rw [hw]
                    exact (by decide : ∀ x y z : Bool, x = ((x ^^ y ^^ z) ^^ y ^^ z)) _ _ _
                  by_cases ha5 : 5 ≤ a.val
                  · by_cases hm₀5 : 5 ≤ m₀.val
                    · exact hkill_1lo_2hi m' a m₀ (by omega) ha5 hm₀5 hm₀a.symm fun w => by
                        rw [hrew w]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (z ^^ x ^^ y)) _ _ _
                    · have hm'5 : 5 ≤ m'.val := (hnotBothLow m₀ m' hm₀m' hm₀O hm'O).resolve_left hm₀5
                      exact hkill_1lo_2hi m₀ a m' (by omega) ha5 hm'5 hm'a.symm fun w => by
                        rw [hrew w]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (y ^^ x ^^ z)) _ _ _
                  · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                    have hm'5 : 5 ≤ m'.val := (hnotBothLow a m' hm'a.symm haO hm'O).resolve_left ha5
                    exact hkill_1lo_2hi a m₀ m' (by omega) hm₀5 hm'5 hm₀m' hrew
          | obsGuess i j =>
            obtain ⟨m', _, hm'o⟩ := hcov hGguess j
            have hm'a : m' ≠ a := fun h => by rw [h, ha] at hm'o; cases hm'o
            exact obs_ne_xor_seedBits I.hobs i a m' hm'a.symm fun w => by
              have hw := hval w
              rw [boolBin_true, I.tr_obs, I.tr_guess, I.digit_of_output hm'o] at hw
              rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · -- Both `r₀` and `r₁` are unused as outputs, so `O_m = 1, O_o = 5`, and `r₂` is the unique `.mix` output `a ≥ 5`!
        push Not at hr₁out
        have h2 := S_mix_card_add_unused_le I.c hinj {r₀, r₁}
          (by rw [huniv]; exact Finset.subset_univ _)
          (fun r hr => by
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact h_earliestMix_isOutput
            · rw [Finset.mem_singleton.mp hr]; exact hr₁out)
        rw [Finset.card_pair hne01] at h2
        have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
        have h5 := hNotObsHigh_of_obs5 hSo5
        let r₂ : Fin I.c.size := ⟨2, by omega⟩
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
        obtain ⟨r_a, _, hra⟩ := S_mix_output_is_gate I.c a haS
        have hr₂ : r_a = r₂ := by
          have hne0 : r_a ≠ r₀ := fun h => h_earliestMix_isOutput a (h ▸ hra)
          have hne1 : r_a ≠ r₁ := fun h => hr₁out a (h ▸ hra)
          have hlt : r_a.val < 3 := by omega
          have : r₁.val = 1 := rfl
          exact Fin.ext (show r_a.val = 2 by omega)
        subst hr₂
        have ha5 : 5 ≤ a.val := h5 a (fun h => by
          have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h); simp at this)
        have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
            ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
          obtain ⟨m, hmS, hmo⟩ := hcov hGguess j
          exact ⟨m, h5 m (fun h => by
              have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this),
            (fun h => by rw [h, hra] at hmo; cases hmo), I.digit_of_output hmo⟩
        obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
        obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
        have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (w.getLsbD m₀.val) := fun w => by
          rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
          exact congrArg _ (hm₀ w)
        have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
        obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
          gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
        have hg1 : ∀ w : u64, I.tr w (.gate r₁) = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) :=
          fun w => htr₁ (I.env w)
        obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (huniv ▸ Finset.mem_univ r₂)])
        have hval2 : ∀ w : u64, w.getLsbD a.val =
            boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
          (I.tr_gate_of_output hra w).symm.trans (G₂.trace_eq (I.env w))
        -- Helper: kill `w[a] = u && Y w` whenever `u` is `obs[p]`, `w[m]`, or `r₀`.
        have hkill_and_wire : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size) (Y : u64 → Bool),
            (∀ k, u = .gate k → k < r₂) → u ≠ .gate r₁ →
            (∀ w, w.getLsbD a.val = (I.tr w u && Y w)) → False := fun u Y hult hne1 heq => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
          · exact I.hobs.obs_and_ne_highBit p a ha5 Y fun w => by simpa [I.tr_obs] using (heq w).symm
          · obtain ⟨m, _, hma, hm⟩ := hU j
            exact highBit_ne_bit_and hma Y fun w => by simpa [I.tr_guess, hm] using heq w
          · have hqlt : q.val < 2 := hult q rfl
            have hq0 : q = r₀ := Fin.ext (by
              have : q ≠ r₁ := fun h => hne1 (congrArg Wire.gate h)
              have : q.val ≠ 1 := fun h => this (Fin.ext h)
              omega)
            subst hq0
            cases isXor₀
            · exact highBit_ne_bit_and hm₀a (fun w => (I.obs w).getLsbD i₀.val && Y w) fun w => by
                have hw := heq w; rw [hg0, boolBin_false] at hw
                rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
            · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {a, m₀} i₀ Finset.card_le_two
                (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                                · exact ha5
                                · rw [Finset.mem_singleton.mp hp]; exact hm₀5)
              have hw := heq w
              rw [hg0, boolBin_true, hi₀1, hhigh a (Finset.mem_insert_self a _),
                hhigh m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                Bool.xor_self, Bool.false_and] at hw
              exact Bool.noConfusion hw
        -- Helper: kill `w[a] = tr r₁` (for `r₂ = r₁ && r₁` or when another term vanishes).
        have hkill_eq_r1 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₁)) → False := fun heq => by
          cases isXor₁ with
          | false =>
            cases hshape₁ with
            | gateGate =>
              exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 isXor₀ fun w => by
                rw [heq w, hg1, boolBin_false, Bool.and_self, hg0]
            | gateObs i =>
              exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [hg1, boolBin_false, I.tr_obs, Bool.and_comm] using (heq w).symm
            | gateGuess j =>
              obtain ⟨m, _, hma, hm⟩ := hU j
              exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [hg1, boolBin_false, I.tr_guess, hm, Bool.and_comm] using heq w
            | obsGuess i j =>
              exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.digit w j) fun w => by
                simpa [hg1, boolBin_false, I.tr_obs, I.tr_guess] using (heq w).symm
          | true =>
            cases hshape₁ with
            | gateGate =>
              exact not_const_highBit a false fun w => by rw [heq w, hg1, boolBin_true, Bool.xor_self]
            | gateObs i =>
              cases isXor₀
              · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha5 hm₀5 i
                have hw := heq w
                simp only [hg1, hg0, I.tr_obs, boolBin_true, boolBin_false, hwa, hwm, hi,
                  Bool.and_false, Bool.false_xor] at hw
                exact Bool.noConfusion hw
              · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                  have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                  rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ z) = (((x ^^ y) ^^ z) ^^ y)) _ _ _
            | gateGuess j =>
              obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
              cases isXor₀
              · have hw := heq (BitVec.twoPow 64 a.val)
                simp only [hg1, hg0, I.tr_guess, boolBin_true, boolBin_false, hm', twoPow_getLsbD,
                  decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
                  Bool.xor_false] at hw
                exact Bool.noConfusion hw
              · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
                  (by have := Finset.card_insert_le a {m₀, m'}; have := Finset.card_le_two (a := m₀) (b := m'); omega)
                  (fun p hp => by
                    rcases Finset.mem_insert.mp hp with rfl | hp
                    · exact ha5
                    rcases Finset.mem_insert.mp hp with rfl | hp
                    · exact hm₀5
                    · rw [Finset.mem_singleton.mp hp]; exact hm'5)
                have hw := heq w
                simp only [hg1, hg0, I.tr_guess, boolBin_true, hm',
                  hlow a (Finset.mem_insert_self a _),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
                  hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))),
                  hi₀, Bool.xor_false] at hw
                exact Bool.noConfusion hw
            | obsGuess i j =>
              obtain ⟨m', hm'5, _, hm'⟩ := hU j
              exact I.hobs.obs_bin_seedBit_impossible ha5 hm'5 true fun w => by
                rw [heq w, hg1, boolBin_true, I.tr_obs, I.tr_guess, hm']; rfl
        cases his2 : G₂.isXor
        · by_cases hL1 : G₂.lhs = .gate r₁
          · by_cases hR1 : G₂.rhs = .gate r₁
            · exact hkill_eq_r1 fun w => by
                simpa [his2, hL1, hR1, boolBin_false, Bool.and_self] using hval2 w
            · exact hkill_and_wire G₂.rhs (fun w => I.tr w G₂.lhs) G₂.rhs_lt hR1 fun w => by
                simpa [his2, boolBin_false, Bool.and_comm] using hval2 w
          · exact hkill_and_wire G₂.lhs (fun w => I.tr w G₂.rhs) G₂.lhs_lt hL1 fun w => by
              simpa [his2, boolBin_false] using hval2 w
        · -- `G₂.isXor = true`: `w[a] = tr lhs ^^ tr rhs`!
          -- Zeroing guess bits used in `r₀, r₁, r₂` collapses `r₀, r₁, r₂` to a small pure-obs formula!
          have hzero_r0 : ∀ w : u64, w.getLsbD m₀.val = false →
              I.tr w (.gate r₀) = if isXor₀ then (I.obs w).getLsbD i₀.val else false := fun w hm0 => by
            rw [hg0, hm0]; cases isXor₀ <;> simp [boolBin]
          -- Helper: on any `S` (`a ∉ S` or `a ∈ S`, all `∈ S` have `≥ 5`), kill collapsed pure-obs formulas!
          have hkill_zero_false : ∀ (Sg : Finset (Fin 64)), a ∉ Sg →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) → w.getLsbD a.val = false) → False :=
            fun Sg haSg h0 => by
              have hw := h0 (BitVec.twoPow 64 a.val) fun m hm => by
                rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haSg hm)]
              rw [twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw; exact Bool.noConfusion hw
          have hkill_zero_bit : ∀ (Sg : Finset (Fin 64)) (p : Fin 64), Sg.card ≤ 4 →
              (∀ m ∈ Sg, 5 ≤ m.val) →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) → w.getLsbD a.val = (I.obs w).getLsbD p.val) →
              False := fun Sg p hSc hSh h0 => by
            obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true (insert a Sg) p
              ((Finset.card_insert_le a Sg).trans (by omega))
              (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                              · exact ha5
                              · exact hSh q hq)
            have hw := h0 w fun m hm => hlow m (Finset.mem_insert_of_mem hm)
            rw [hlow a (Finset.mem_insert_self a _), hp1] at hw; exact Bool.noConfusion hw
          have hkill_zero_xor2 : ∀ (Sg : Finset (Fin 64)) (p q : Fin 64), Sg.card ≤ 2 →
              a ∉ Sg → (∀ m ∈ Sg, 5 ≤ m.val) →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) →
                w.getLsbD a.val = ((I.obs w).getLsbD p.val ^^ (I.obs w).getLsbD q.val)) → False :=
            fun Sg p q hSc haSg hSh h0 => by
              by_cases hpq : p = q
              · subst hpq
                exact hkill_zero_false Sg haSg fun w hw => by simpa [Bool.xor_self] using h0 w hw
              · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor (insert a Sg) p q
                  ((Finset.card_insert_le a Sg).trans (by omega))
                  (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                  · exact ha5
                                  · exact hSh r hr) hpq
                have hw := h0 w fun m hm => hlow m (Finset.mem_insert_of_mem hm)
                rw [hlow a (Finset.mem_insert_self a _)] at hw
                exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
          have hkill_zero_and2 : ∀ (Sg : Finset (Fin 64)) (p q : Fin 64), Sg.card ≤ 2 →
              (∀ m ∈ Sg, 5 ≤ m.val) →
              (∀ w : u64, (∀ m ∈ Sg, w.getLsbD m.val = false) →
                w.getLsbD a.val = ((I.obs w).getLsbD p.val && (I.obs w).getLsbD q.val)) → False :=
            fun Sg p q hSc hSh h0 => by
              obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and (insert a Sg) p q
                ((Finset.card_insert_le a Sg).trans (by omega))
                (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                · exact ha5
                                · exact hSh r hr)
              have hw := h0 w fun m hm => hlow m (Finset.mem_insert_of_mem hm)
              rw [hlow a (Finset.mem_insert_self a _), hp1, hq1] at hw; exact Bool.noConfusion hw
          -- Classify each wire `< r₂` when `r₁` is NOT used vs when `r₁` IS used:
          have hwire_lt : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
              (∀ k, u = .gate k → k < r₂) →
              (∃ p : Fin 64, u = .input (Fin.castAdd _ p)) ∨
              (∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j)) ∨
              u = .gate r₀ ∨ u = .gate r₁ := fun u hult => by
            rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · exact Or.inl ⟨p, rfl⟩
            · exact Or.inr (Or.inl ⟨j, rfl⟩)
            · have hqlt : q.val < 2 := hult q rfl
              rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h1
              · exact Or.inr (Or.inr (Or.inl (congrArg Wire.gate (Fin.ext (by omega)))))
              · exact Or.inr (Or.inr (Or.inr (congrArg Wire.gate (Fin.ext (by simp [r₁, h1])))))
          -- First: handle `lhs = rhs` (`w[a] = false`)
          by_cases hlr : G₂.lhs = G₂.rhs
          · exact not_const_highBit a false fun w => by
              simpa [his2, hlr, boolBin_true, Bool.xor_self] using hval2 w
          -- Helper: kill `w[a] = tr r₁ ^^ f w` when `f` is `obs[p]`, `w[m]`, or `r₀`!
          have hkill_r1_xor_obs : ∀ (p : Fin 64),
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₁) ^^ (I.obs w).getLsbD p.val)) → False :=
            fun p heq => by
              cases hshape₁ with
              | gateGate =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_bit {m₀} p (by simp) (by simpa using hm₀5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                      simpa using this
                  · exact hkill_zero_xor2 {m₀} i₀ p (by simp) (by simpa using hm₀a.symm)
                      (by simpa using hm₀5) fun w hw => by
                        have := heq w
                        rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                        simpa using this
                · exact affine1_ne_highBit I.hobs p a false ha5 fun w => by
                    simpa [hg1, boolBin_true, Bool.xor_self, Bool.false_xor, Bool.xor_false] using heq w
              | gateObs i =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_bit {m₀} p (by simp) (by simpa using hm₀5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                      simpa using this
                  · -- `w[a] = ((obs[i₀] ^^ w[m₀]) && obs[i]) ^^ obs[p]`: when `w[m₀] = 0`, `(obs[i₀] && obs[i]) ^^ obs[p]`!
                    by_cases hpi₀ : p = i₀
                    · subst hpi₀
                      by_cases hpi : p = i
                      · subst hpi
                        exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                          have := heq w
                          rw [hg1, boolBin_false, I.tr_obs,
                            hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                          simpa [Bool.and_self, Bool.xor_self] using this
                      · obtain ⟨w, hlow, hp1, hi0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p i
                          Finset.card_le_two
                          (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                          · exact ha5
                                          · rw [Finset.mem_singleton.mp hq]; exact hm₀5) hpi
                        have hw := heq w
                        rw [hg1, boolBin_false, I.tr_obs,
                          hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                          hlow a (Finset.mem_insert_self a _), hp1, hi0] at hw
                        exact Bool.noConfusion hw
                    · obtain ⟨w, hlow, hp1, hi₀0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p i₀
                        Finset.card_le_two
                        (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                        · exact ha5
                                        · rw [Finset.mem_singleton.mp hq]; exact hm₀5) hpi₀
                      have hw := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                        hlow a (Finset.mem_insert_self a _), hp1, hi₀0] at hw
                      exact Bool.noConfusion hw
                · cases isXor₀
                  · exact hkill_zero_xor2 {m₀} i p (by simp) (by simpa using hm₀a.symm)
                      (by simpa using hm₀5) fun w hw => by
                        have := heq w
                        rw [hg1, boolBin_true, I.tr_obs, hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                        simpa using this
                  · -- `w[a] = obs[i₀] ^^ w[m₀] ^^ obs[i] ^^ obs[p]`!
                    by_cases h1 : i₀ = i
                    · subst h1
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, (((x ^^ y) ^^ x) ^^ z) = (z ^^ y)) _ _ _
                    by_cases h2 : i₀ = p
                    · subst h2
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, (((x ^^ y) ^^ z) ^^ x) = (z ^^ y)) _ _ _
                    by_cases h3 : i = p
                    · subst h3
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                        rw [hw]; exact (by decide : ∀ x y z : Bool, (((x ^^ y) ^^ z) ^^ z) = (x ^^ y)) _ _ _
                    obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_xor_highBits a m₀ i₀ i p ha5 hm₀5 h1 h2 h3
                    apply hw
                    have h' := heq w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at h'
                    rw [h']; exact (by decide : ∀ x y z u : Bool, ((((x ^^ y) ^^ z) ^^ u) ^^ y) = (x ^^ z ^^ u)) _ _ _ _
              | gateGuess j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_bit {m'} p (by simp) (by simpa using hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm', hw m' (Finset.mem_singleton_self m')] at this
                    simpa using this
                · cases isXor₀
                  · exact hkill_zero_bit {m₀, m'} p (Finset.card_le_two.trans (by omega))
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                      simpa using this
                  · exact hkill_zero_xor2 {m₀, m'} i₀ p Finset.card_le_two
                      (by simp [hm₀a.symm, hm'a.symm])
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                      simpa using this
              | obsGuess i j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_bit {m'} p (by simp) (by simpa using hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hw m' (Finset.mem_singleton_self m')] at this
                    simpa using this
                · exact hkill_zero_xor2 {m'} i p (by simp) (by simpa using hm'a.symm)
                    (by simpa using hm'5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                        hw m' (Finset.mem_singleton_self m')] at this
                      simpa using this
          have hkill_r1_xor_seed : ∀ (m : Fin 64), 5 ≤ m.val → m ≠ a →
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₁) ^^ w.getLsbD m.val)) → False :=
            fun m hm5 hma heq => by
              cases hshape₁ with
              | gateGate =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_false {m₀, m} (by simp [hm₀a.symm, hma.symm]) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, Bool.and_self,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                  · exact hkill_zero_bit {m₀, m} i₀ (Finset.card_le_two.trans (by decide))
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, Bool.and_self,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                · exact hkill_zero_false {m} (by simpa using hma.symm) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, Bool.xor_self, hw m (Finset.mem_singleton_self m)] at this
                    simpa using this
              | gateObs i =>
                cases isXor₁
                · cases isXor₀
                  · exact hkill_zero_false {m₀, m} (by simp [hm₀a.symm, hma.symm]) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                  · exact hkill_zero_and2 {m₀, m} i₀ i Finset.card_le_two
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                · cases isXor₀
                  · exact hkill_zero_bit {m₀, m} i (Finset.card_le_two.trans (by decide))
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
                  · exact hkill_zero_xor2 {m₀, m} i₀ i Finset.card_le_two
                      (by simp [hm₀a.symm, hma.symm])
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact hm₀5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                      simpa using this
              | gateGuess j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_false {m', m} (by simp [hm'a.symm, hma.symm]) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hw m' (Finset.mem_insert_self m' _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
                · cases isXor₀
                  · exact hkill_zero_false {m₀, m', m} (by simp [hm₀a.symm, hm'a.symm, hma.symm]) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)))] at this
                      simpa using this
                  · exact hkill_zero_bit {m₀, m', m} i₀
                      (by have := Finset.card_insert_le m₀ {m', m}; have := Finset.card_le_two (a := m') (b := m); omega)
                      (fun q hq => by
                        rcases Finset.mem_insert.mp hq with rfl | hq
                        · exact hm₀5
                        rcases Finset.mem_insert.mp hq with rfl | hq
                        · exact hm'5
                        · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_true, I.tr_guess, hm',
                        hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                        hw m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                        hw m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)))] at this
                      simpa using this
              | obsGuess i j =>
                obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
                cases isXor₁
                · exact hkill_zero_false {m', m} (by simp [hm'a.symm, hma.symm]) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hw m' (Finset.mem_insert_self m' _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
                · exact hkill_zero_bit {m', m} i (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm'5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                      hw m' (Finset.mem_insert_self m' _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
          have hkill_r1_xor_r0 :
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₁) ^^ I.tr w (.gate r₀))) → False := fun heq => by
            cases hshape₁ with
            | gateGate =>
              cases isXor₁
              · exact not_const_highBit a false fun w => by
                  simpa [hg1, boolBin_false, Bool.and_self, Bool.xor_self] using heq w
              · exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 isXor₀ fun w => by
                  simpa [hg1, hg0, boolBin_true, Bool.xor_self, Bool.false_xor] using heq w
            | gateObs i =>
              cases isXor₁
              · cases isXor₀
                · exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs,
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa using this
                · by_cases hi₀i : i₀ = i
                  · subst hi₀i
                    exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                      have := heq w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                      simpa [Bool.and_self, Bool.xor_self] using this
                  · obtain ⟨w, hlow, hi₀1, hi0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} i₀ i
                      Finset.card_le_two
                      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                      · exact ha5
                                      · rw [Finset.mem_singleton.mp hq]; exact hm₀5) hi₀i
                    have hw := heq w
                    rw [hg1, boolBin_false, I.tr_obs,
                      hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                      hlow a (Finset.mem_insert_self a _), hi₀1, hi0] at hw
                    exact Bool.noConfusion hw
              · exact affine1_ne_highBit I.hobs i a false ha5 fun w => by
                  have hw := heq w; rw [hg1, boolBin_true, I.tr_obs] at hw
                  rw [hw, Bool.xor_false]
                  exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _
            | gateGuess j =>
              obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
              cases isXor₁
              · cases isXor₀
                · exact hkill_zero_false {m₀} (by simpa using hm₀a.symm) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa using this
                · exact hkill_zero_bit {m₀, m'} i₀ (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
              · exact highBit_ne_boolBin_bits hm'a hm'a false fun w => by
                  have hw := heq w; rw [hg1, boolBin_true, I.tr_guess, hm'] at hw
                  rw [hw, boolBin_false, Bool.and_self]
                  exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _
            | obsGuess i j =>
              obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j
              cases isXor₁
              · cases isXor₀
                · exact hkill_zero_false {m₀, m'} (by simp [hm₀a.symm, hm'a.symm]) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
                · exact hkill_zero_bit {m₀, m'} i₀ (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
              · cases isXor₀
                · exact hkill_zero_bit {m₀, m'} i (Finset.card_le_two.trans (by decide))
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
                · exact hkill_zero_xor2 {m₀, m'} i i₀ Finset.card_le_two
                    (by simp [hm₀a.symm, hm'a.symm])
                    (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                    · exact hm₀5
                                    · rw [Finset.mem_singleton.mp hq]; exact hm'5) fun w hw => by
                    have := heq w
                    rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
          have hkill_r0_xor_obs : ∀ (p : Fin 64),
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ (I.obs w).getLsbD p.val)) → False :=
            fun p heq => by
              cases isXor₀
              · exact hkill_zero_bit {m₀} p (by simp) (by simpa using hm₀5) fun w hw => by
                  have := heq w
                  rw [hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this; simpa using this
              · exact hkill_zero_xor2 {m₀} i₀ p (by simp) (by simpa using hm₀a.symm)
                  (by simpa using hm₀5) fun w hw => by
                    have := heq w
                    rw [hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this; simpa using this
          have hkill_r0_xor_seed : ∀ (m : Fin 64), 5 ≤ m.val → m ≠ a →
              (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ w.getLsbD m.val)) → False :=
            fun m hm5 hma heq => by
              cases isXor₀
              · exact hkill_zero_false {m₀, m} (by simp [hm₀a.symm, hma.symm]) fun w hw => by
                  have := heq w
                  rw [hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
              · exact hkill_zero_bit {m₀, m} i₀ (Finset.card_le_two.trans (by decide))
                  (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                  · exact hm₀5
                                  · rw [Finset.mem_singleton.mp hq]; exact hm5) fun w hw => by
                  have := heq w
                  rw [hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
          rcases hwire_lt G₂.lhs G₂.lhs_lt with ⟨p, hL⟩ | ⟨j, hL⟩ | hL | hL <;>
            rcases hwire_lt G₂.rhs G₂.rhs_lt with ⟨q, hR⟩ | ⟨j', hR⟩ | hR | hR
          · exact I.hobs.obs_xor_obs_ne_highBit p q a ha5 fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs] using (hval2 w).symm
          · obtain ⟨m', hm'5, _, hm'⟩ := hU j'
            exact I.hobs.obs_bin_seedBit_impossible ha5 hm'5 true fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, I.tr_guess, hm'] using hval2 w
          · exact hkill_r0_xor_obs p fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval2 w
          · exact hkill_r1_xor_obs p fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval2 w
          · obtain ⟨m, hm5, _, hm⟩ := hU j
            exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs, I.tr_guess, hm, Bool.xor_comm] using hval2 w
          · obtain ⟨m, _, hma, hm⟩ := hU j
            obtain ⟨m', _, hm'a, hm'⟩ := hU j'
            exact highBit_ne_boolBin_bits hma hm'a true fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm, hm'] using hval2 w
          · obtain ⟨m, hm5, hma, hm⟩ := hU j
            exact hkill_r0_xor_seed m hm5 hma fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm, Bool.xor_comm] using hval2 w
          · obtain ⟨m, hm5, hma, hm⟩ := hU j
            exact hkill_r1_xor_seed m hm5 hma fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm, Bool.xor_comm] using hval2 w
          · exact hkill_r0_xor_obs q fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs] using hval2 w
          · obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            exact hkill_r0_xor_seed m' hm'5 hm'a fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm'] using hval2 w
          · exact hlr (hL.trans hR.symm)
          · exact hkill_r1_xor_r0 fun w => by
              simpa [his2, hL, hR, boolBin_true, Bool.xor_comm] using hval2 w
          · exact hkill_r1_xor_obs q fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_obs] using hval2 w
          · obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            exact hkill_r1_xor_seed m' hm'5 hm'a fun w => by
              simpa [his2, hL, hR, boolBin_true, I.tr_guess, hm'] using hval2 w
          · exact hkill_r1_xor_r0 fun w => by
              simpa [his2, hL, hR, boolBin_true] using hval2 w
          · exact hlr (hL.trans hR.symm)
    · -- `G_m = 2`, `O_m = 1, O_o = 5`, 1 non-mix gate (`G_c = 1` or `G_o = 1` or `G_g = 1`)
      have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
      have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
      have hSm1 : (outputsOf I.c .mix).card = 1 := by omega
      have h5 := hNotObsHigh_of_obs5 hSo5
      obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
      obtain ⟨r₁, hr₁M, ha⟩ := S_mix_output_is_gate I.c a haS
      have ha5 : 5 ≤ a.val := h5 a (fun h => by
        have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h); simp at this)
      have hne01 : r₀ ≠ r₁ := fun h => h_earliestMix_isOutput a (h ▸ ha)
      have hGmix_pair : gatesOf I.c .mix = {r₀, r₁} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
          (by rw [Finset.card_pair hne01, hGm2])).symm
      obtain ⟨⟨isXor₀, uObs₀, uGuess₀, _, _, _, htr₀⟩, huObs₀, huGuess₀⟩ :=
        earliestMixGate_inputs I.c hmin
      have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
          boolBin isXor₀ (I.tr w uObs₀) (I.tr w uGuess₀) := fun w => htr₀ (I.env w)
      obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
      have hval1 : ∀ w : u64, w.getLsbD a.val =
          boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
        (I.tr_gate_of_output ha w).symm.trans (G₁.trace_eq (I.env w))
      by_cases hGg : (gatesOf I.c .guess).card = 0
      · -- `G_g = 0`, so `G_c + G_o = 1`! Every guess wire is a direct seed bit `w[m]` (`5 ≤ m, m ≠ a`).
        have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
            ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
          obtain ⟨m, hmS, hmo⟩ := hcov hGg j
          exact ⟨m, h5 m (fun h => by
              have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this),
            (fun h => by rw [h, ha] at hmo; cases hmo), I.digit_of_output hmo⟩
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (digitWidth I.rs), uGuess₀ = .input (Fin.natAdd 64 j₀) := by
          rcases wire_cases uGuess₀ with ⟨p, rfl⟩ | ⟨j₀, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huGuess₀; simp at huGuess₀
          · exact ⟨j₀, rfl⟩
          · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr huGuess₀) (Finset.notMem_empty k)
        obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
        have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ (I.tr w uObs₀) (w.getLsbD m₀.val) := fun w => by
          rw [hg0, hj₀, I.tr_guess, hm₀]
        have hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 1 := by omega
        -- Every guess-free wire `< r₁` is either `obs[p]` or `ObsDepth1`!
        have hgf_shape : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (wireClass I.c u).hasGuess = false →
            (∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
            ObsDepth1 I.obs (fun w => I.tr w u) := fun u hu => by
          rcases wire_cases_guessFree hu with ⟨p, rfl⟩ | ⟨s, rfl, hsG⟩
          · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
          · right
            by_cases hsc : wireClass I.c (.gate s) = .const
            · exact .const (I.tr 0#64 (.gate s)) fun w =>
                trace_const_of_empty_support I.c _ hsc (I.env w) (I.env 0#64)
            obtain ⟨Gs⟩ := binGate_of_nonconst I.c s hsc
            have hsng : (wireClass I.c (.gate s)).hasGuess = false := by
              rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
            have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
              ((congrArg WireClass.hasGuess Gs.wireClass_eq.symm).trans hsng)
            have hsub : ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
                (∀ k, v = .gate k → k < s) → (wireClass I.c v).hasGuess = false →
                ∃ p : Fin 64, v = .input (Fin.castAdd _ p) := fun v hvlt hv =>
              (wire_cases_guessFree hv).resolve_right fun ⟨k, hk, hkG⟩ => by
                have hdisj : Disjoint (gatesOf I.c .const) (gatesOf I.c .obs) :=
                  Finset.disjoint_left.mpr fun x h1 h2 => by
                    have := (mem_gatesOf.mp h1).symm.trans (mem_gatesOf.mp h2); simp at this
                have hcard1 : (gatesOf I.c .const ∪ gatesOf I.c .obs).card ≤ 1 := by
                  rw [Finset.card_union_of_disjoint hdisj]; exact hSmall
                exact lt_irrefl _ ((Finset.card_le_one.mp hcard1 k hkG s hsG) ▸ hvlt k hk)
            obtain ⟨p, hp⟩ := hsub Gs.lhs Gs.lhs_lt hl
            obtain ⟨q, hq⟩ := hsub Gs.rhs Gs.rhs_lt hr
            cases his : Gs.isXor
            · exact .and2 p q fun w => by
                rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_false, hp, hq,
                  ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
            · exact .xor2 p q fun w => by
                rw [InvCircuit.tr, Gs.trace_eq, his, boolBin_true, hp, hq,
                  ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
        -- Classify every wire `< r₁` as guess-free, seed bit `w[m]`, or `.gate r₀`!
        have harg1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k, u = .gate k → k < r₁) →
            ((wireClass I.c u).hasGuess = false ∧
              ((∃ p : Fin 64, ∀ w, I.tr w u = (I.obs w).getLsbD p.val) ∨
                ObsDepth1 I.obs (fun w => I.tr w u))) ∨
            (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w, I.tr w u = w.getLsbD m.val) ∨
            u = .gate r₀ := fun u hult => by
          cases hgu : (wireClass I.c u).hasGuess
          · exact Or.inl ⟨rfl, hgf_shape u hgu⟩
          · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · rw [wireClass_castAdd] at hgu; cases hgu
            · exact Or.inr (Or.inl (by
                obtain ⟨m, hm5, hma, hm⟩ := hU j
                exact ⟨m, hm5, hma, fun w => by rw [I.tr_guess, hm]⟩))
            · cases hqo : (wireClass I.c (.gate q)).hasObs
              · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu))
                  (Finset.notMem_empty q)
              · have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) :=
                  hGmix_pair ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu)
                rcases Finset.mem_insert.mp hqM with rfl | hq1
                · exact Or.inr (Or.inr rfl)
                · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
        have huObs₀_shape := hgf_shape uObs₀ (by rw [huObs₀])
        -- Helper: kill `w[a] = f w` where `f` is obs-bit or `ObsDepth1`
        have hkill_gf : ∀ {f : u64 → Bool},
            ((∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨ ObsDepth1 I.obs f) →
            (∀ w, w.getLsbD a.val = f w) → False := fun hf heq => by
          rcases hf with ⟨p, hp⟩ | hD
          · exact affine1_ne_highBit I.hobs p a false ha5 fun w => by rw [heq w, hp w, Bool.xor_false]
          · exact obsDepth1_ne_highBit I.hobs ha5 hD heq
        -- Helper: kill `w[a] = f w && Y w` when `f` is obs-bit or `ObsDepth1` (unless `f = const true`)
        have hkill_and_gf : ∀ {f : u64 → Bool} (Y : u64 → Bool),
            ((∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨ ObsDepth1 I.obs f) →
            (∀ w, w.getLsbD a.val = (f w && Y w)) → (∀ w, f w = true) ∨ False := fun Y hf heq => by
          rcases hf with ⟨p, hp⟩ | hD
          · exact Or.inr (I.hobs.obs_and_ne_highBit p a ha5 Y fun w => by rw [heq w, hp w])
          · cases hD with
            | const b hb =>
              cases b
              · exact Or.inr (not_const_highBit a false fun w => by rw [heq w, hb w, Bool.false_and])
              · exact Or.inl hb
            | xor2 p q hpq =>
              exact Or.inr (obs_xor_obs_and_ne_highBit I.hobs p q a ha5 Y fun w => by
                rw [heq w, hpq w])
            | and2 p q hpq =>
              exact Or.inr (I.hobs.obs_and_ne_highBit p a ha5
                (fun w => (I.obs w).getLsbD q.val && Y w) fun w => by rw [heq w, hpq w, Bool.and_assoc])
        -- Helper: kill `w[a] = tr r₀`
        have hkill_eq_r0 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False := fun heq => by
          cases isXor₀
          · exact highBit_ne_bit_and hm₀a (fun w => I.tr w uObs₀) fun w => by
              simpa [hg0', boolBin_false, Bool.and_comm] using heq w
          · rcases huObs₀_shape with ⟨p, hp⟩ | hD
            · exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                rw [heq w, hg0', boolBin_true, hp w]; rfl
            · cases hD with
              | const b hb =>
                exact not_const_highBit a b fun w => by
                  -- wait `w[a] = b ^^ w[m₀]`: plug `0` and `twoPow a`!
                  have h0 := heq 0#64
                  have h1 := heq (BitVec.twoPow 64 a.val)
                  simp only [hg0', boolBin_true, hb, BitVec.getLsbD_zero, twoPow_getLsbD,
                    decide_true, decide_eq_false hm₀a, Bool.xor_false] at h0 h1
                  rw [← h0] at h1; exact (Bool.noConfusion h1 : False).elim
              | xor2 p q hpq =>
                exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                  have hw := heq w; rw [hg0', boolBin_true, hpq w] at hw
                  rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
              | and2 p q hpq =>
                exact obs_and_ne_xor_highBits I.hobs p a m₀ hm₀a.symm ha5 hm₀5
                  (fun w => (I.obs w).getLsbD q.val) fun w => by
                    have hw := heq w; rw [hg0', boolBin_true, hpq w] at hw
                    rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
        -- Helper: kill `w[a] = f w ^^ g w` where `f` is guess-free and `g` is `w[m]`
        have hkill_gf_xor_seed : ∀ {f : u64 → Bool} (m : Fin 64), 5 ≤ m.val → m ≠ a →
            ((∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨ ObsDepth1 I.obs f) →
            (∀ w, w.getLsbD a.val = (f w ^^ w.getLsbD m.val)) → False := fun m hm5 hma hf heq => by
          rcases hf with ⟨p, hp⟩ | hD
          · exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
              rw [heq w, hp w]; rfl
          · cases hD with
            | const b hb =>
              have h0 := heq 0#64
              have h1 := heq (BitVec.twoPow 64 a.val)
              simp only [hb, BitVec.getLsbD_zero, twoPow_getLsbD, decide_true,
                decide_eq_false hma, Bool.xor_false] at h0 h1
              rw [← h0] at h1; exact Bool.noConfusion h1
            | xor2 p q hpq =>
              exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha5 hm5 hma.symm fun w => by
                have hw := heq w; rw [hpq w] at hw
                rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
            | and2 p q hpq =>
              exact obs_and_ne_xor_highBits I.hobs p a m hma.symm ha5 hm5
                (fun w => (I.obs w).getLsbD q.val) fun w => by
                  have hw := heq w; rw [hpq w] at hw
                  rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
        -- Helper: kill `w[a] = f w ^^ tr r₀` where `f` is guess-free!
        -- Notice `G_c + G_o ≤ 1`, so at most ONE non-input obs/const gate exists!
        -- That means if `uObs₀` is a gate `s` AND `f` is a gate `s'`, then `s = s'`!
        -- Even simpler: when `w[m₀] = 0`, `tr r₀` is `0` (if `isXor₀ = false`) or `tr uObs₀` (if `isXor₀ = true`).
        -- Wait: if `isXor₀ = false`, `w[a] = f w` whenever `w[m₀] = 0`!
        -- And if `isXor₀ = true`, `w[a] ^^ w[m₀] = f w ^^ tr uObs₀`!
        have hkill_gf_xor_r0 : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size),
            (wireClass I.c u).hasGuess = false →
            (∀ w, w.getLsbD a.val = (I.tr w u ^^ I.tr w (.gate r₀))) → False := fun u hu heq => by
          have hfu := hgf_shape u hu
          cases isXor₀
          · -- `w[a] = f w ^^ (tr uObs₀ && w[m₀])`, so when `w[m₀] = 0`, `w[a] = f w`!
            rcases hfu with ⟨p, hp⟩ | hD
            · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true {a, m₀} p
                (Finset.card_le_two.trans (by decide))
                (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                · exact ha5
                                · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
              have hw := heq w
              rw [hg0', boolBin_false, hp w, hlow a (Finset.mem_insert_self a _),
                hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                hp1, Bool.and_false, Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · cases hD with
              | const b hb =>
                have h0 := heq 0#64
                have h1 := heq (BitVec.twoPow 64 a.val)
                simp only [hg0', boolBin_false, hb, BitVec.getLsbD_zero, twoPow_getLsbD,
                  decide_true, decide_eq_false hm₀a, Bool.and_false, Bool.xor_false] at h0 h1
                rw [← h0] at h1; exact Bool.noConfusion h1
              | xor2 p q hpq =>
                by_cases hpq' : p = q
                · subst hpq'
                  have hw := heq (BitVec.twoPow 64 a.val)
                  simp only [hg0', boolBin_false, hpq, Bool.xor_self, twoPow_getLsbD,
                    decide_true, decide_eq_false hm₀a, Bool.and_false] at hw
                  exact Bool.noConfusion hw
                · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor {a, m₀} p q
                    (Finset.card_le_two.trans (by decide))
                    (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                    · exact ha5
                                    · rw [Finset.mem_singleton.mp hr]; exact hm₀5) hpq'
                  have hw := heq w
                  rw [hg0', boolBin_false, hpq w, hlow a (Finset.mem_insert_self a _),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                    Bool.and_false, Bool.xor_false] at hw
                  exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
              | and2 p q hpq =>
                obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and {a, m₀} p q
                  (Finset.card_le_two.trans (by decide))
                  (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                                  · exact ha5
                                  · rw [Finset.mem_singleton.mp hr]; exact hm₀5)
                have hw := heq w
                rw [hg0', boolBin_false, hpq w, hlow a (Finset.mem_insert_self a _),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                  hp1, hq1, Bool.and_false, Bool.xor_false] at hw
                exact Bool.noConfusion hw
          · -- `isXor₀ = true`: `w[a] ^^ w[m₀] = tr u ^^ tr uObs₀`!
            -- Since `G_c + G_o ≤ 1`, if BOTH `u` and `uObs₀` are gates, they are the SAME gate (`u = uObs₀`), so `tr u ^^ tr uObs₀ = false`!
            have hxor : ∀ w, (I.tr w u ^^ I.tr w uObs₀) = (w.getLsbD a.val ^^ w.getLsbD m₀.val) := fun w => by
              have hw := heq w; rw [hg0', boolBin_true] at hw
              rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ y) = ((x ^^ (y ^^ z)) ^^ z)) _ _ _
            have hkill_bit_gf : ∀ (p : Fin 64) {f : u64 → Bool},
                ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨ ObsDepth1 I.obs f) →
                (∀ w, ((I.obs w).getLsbD p.val ^^ f w) = (w.getLsbD a.val ^^ w.getLsbD m₀.val)) → False :=
              fun p f hf hfg => by
                rcases hf with ⟨q, hq⟩ | hD
                · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                    simpa [hq w] using hfg w
                · cases hD with
                  | const b hb =>
                    cases b
                    · exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hb w, Bool.xor_false] at hw
                        rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    · obtain ⟨w, hlow, hp0⟩ := I.hobs.highBits_zero_obs_false {a, m₀} p
                        (Finset.card_le_two.trans (by decide))
                        (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq
                                        · exact ha5
                                        · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
                      have hw := hfg w
                      rw [hb w, hp0, hlow a (Finset.mem_insert_self a _),
                        hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))] at hw
                      exact Bool.noConfusion hw
                  | xor2 q r hqr =>
                    by_cases h1 : p = q
                    · subst h1
                      exact I.hobs.obs_bin_seedBit_impossible (i := r) ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hqr w] at hw
                        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hw
                        rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    by_cases h2 : p = r
                    · subst h2
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hqr w] at hw
                        rw [boolBin_true]
                        have h' : (I.obs w).getLsbD q.val = (w.getLsbD a.val ^^ w.getLsbD m₀.val) := by
                          rw [← hw]; exact (by decide : ∀ x y : Bool, y = (x ^^ (y ^^ x))) _ _
                        rw [h']; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    by_cases h3 : q = r
                    · subst h3
                      exact I.hobs.obs_bin_seedBit_impossible ha5 hm₀5 true fun w => by
                        have hw := hfg w; rw [hqr w, Bool.xor_self, Bool.xor_false] at hw
                        rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
                    obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_xor_highBits a m₀ p q r ha5 hm₀5 h1 h2 h3
                    apply hw
                    have h' := hfg w; rw [hqr w, ← Bool.xor_assoc] at h'; exact h'.symm
                  | and2 q r hqr =>
                    by_cases hpq : p = q
                    · subst hpq
                      by_cases hpr : p = r
                      · subst hpr
                        have hw := hfg (BitVec.twoPow 64 a.val)
                        simp only [hqr, Bool.and_self, Bool.xor_self, twoPow_getLsbD,
                          decide_true, decide_eq_false hm₀a, Bool.xor_false] at hw
                        exact Bool.noConfusion hw
                      · obtain ⟨w, hlow, hp1, hr0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p r
                          Finset.card_le_two
                          (fun s hs => by rcases Finset.mem_insert.mp hs with rfl | hs
                                          · exact ha5
                                          · rw [Finset.mem_singleton.mp hs]; exact hm₀5) hpr
                        have hw := hfg w
                        rw [hqr w, hp1, hr0, hlow a (Finset.mem_insert_self a _),
                          hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))] at hw
                        exact Bool.noConfusion hw
                    · obtain ⟨w, hlow, hp1, hq0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p q
                        Finset.card_le_two
                        (fun s hs => by rcases Finset.mem_insert.mp hs with rfl | hs
                                        · exact ha5
                                        · rw [Finset.mem_singleton.mp hs]; exact hm₀5) hpq
                      have hw := hfg w
                      rw [hqr w, hp1, hq0, hlow a (Finset.mem_insert_self a _),
                        hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))] at hw
                      exact Bool.noConfusion hw
            rcases wire_cases_guessFree hu with ⟨p, rfl⟩ | ⟨s, rfl, hsG⟩
            · exact hkill_bit_gf p huObs₀_shape fun w => by simpa [I.tr_obs] using hxor w
            · rcases wire_cases_guessFree (by rw [huObs₀] : (wireClass I.c uObs₀).hasGuess = false) with
                ⟨p, hp⟩ | ⟨s', hs', hs'G⟩
              · exact hkill_bit_gf p hfu fun w => by
                  simpa [hp, I.tr_obs, Bool.xor_comm] using hxor w
              · have hdisj : Disjoint (gatesOf I.c .const) (gatesOf I.c .obs) :=
                  Finset.disjoint_left.mpr fun x h1 h2 => by
                    have := (mem_gatesOf.mp h1).symm.trans (mem_gatesOf.mp h2); simp at this
                have hcard1 : (gatesOf I.c .const ∪ gatesOf I.c .obs).card ≤ 1 := by
                  rw [Finset.card_union_of_disjoint hdisj]; exact hSmall
                have hss : s = s' := Finset.card_le_one.mp hcard1 s hsG s' hs'G
                have hw := hxor (BitVec.twoPow 64 a.val)
                simp only [hs', hss, Bool.xor_self, twoPow_getLsbD, decide_true,
                  decide_eq_false hm₀a, Bool.xor_false] at hw
                exact Bool.noConfusion hw
        -- Now dispatch `G₁.isXor` on `G₁.lhs, G₁.rhs`!
        cases his1 : G₁.isXor
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨_, hL⟩ | ⟨m, _, hma, hL⟩ | hL
          · rcases hkill_and_gf (fun w => I.tr w G₁.rhs) hL
                (fun w => by simpa [his1, boolBin_false] using hval1 w) with hL1 | hF
            · rcases harg1 G₁.rhs G₁.rhs_lt with ⟨_, hR⟩ | ⟨m', _, hm'a, hR⟩ | hR
              · exact hkill_gf hR fun w => by rw [hval1 w, his1, boolBin_false, hL1 w, Bool.true_and]
              · exact highBit_ne_boolBin_bits hm'a hm'a false fun w => by
                  rw [hval1 w, his1, boolBin_false, hL1 w, Bool.true_and, hR w, boolBin_false, Bool.and_self]
              · exact hkill_eq_r0 fun w => by
                  rw [hval1 w, his1, boolBin_false, hL1 w, Bool.true_and, hR]
            · exact hF
          · exact highBit_ne_bit_and hma (fun w => I.tr w G₁.rhs) fun w => by
              simpa [his1, boolBin_false, hL w] using hval1 w
          · rcases harg1 G₁.rhs G₁.rhs_lt with ⟨_, hR⟩ | ⟨m', _, hm'a, hR⟩ | hR
            · rcases hkill_and_gf (fun w => I.tr w G₁.lhs) hR
                  (fun w => by simpa [his1, boolBin_false, Bool.and_comm] using hval1 w) with hR1 | hF
              · exact hkill_eq_r0 fun w => by
                  rw [hval1 w, his1, boolBin_false, hR1 w, Bool.and_true, hL]
              · exact hF
            · exact highBit_ne_bit_and hm'a (fun w => I.tr w G₁.lhs) fun w => by
                simpa [his1, boolBin_false, hR w, Bool.and_comm] using hval1 w
            · exact hkill_eq_r0 fun w => by
                simpa [his1, hL, hR, boolBin_false, Bool.and_self] using hval1 w
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨hLng, hL⟩ | ⟨m, hm5, hma, hL⟩ | hL <;>
            rcases harg1 G₁.rhs G₁.rhs_lt with ⟨hRng, hR⟩ | ⟨m', hm'5, hm'a, hR⟩ | hR
          · exact obsDepth1_bin_ne_highBit I.hobs ha5 true hL hR fun w => by
              simpa [his1] using hval1 w
          · exact hkill_gf_xor_seed m' hm'5 hm'a hL fun w => by
              simpa [his1, boolBin_true, hR w] using hval1 w
          · exact hkill_gf_xor_r0 G₁.lhs hLng fun w => by simpa [his1, hR, boolBin_true] using hval1 w
          · exact hkill_gf_xor_seed m hm5 hma hR fun w => by
              simpa [his1, boolBin_true, hL w, Bool.xor_comm] using hval1 w
          · exact highBit_ne_boolBin_bits hma hm'a true fun w => by
              simpa [his1, boolBin_true, hL w, hR w] using hval1 w
          · cases isXor₀
            · have hw := hval1 (BitVec.twoPow 64 a.val)
              simp only [his1, hR, boolBin_true, hL, hg0', boolBin_false, twoPow_getLsbD,
                decide_true, decide_eq_false hma, decide_eq_false hm₀a, Bool.and_false,
                Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · -- `w[a] = w[m] ^^ tr uObs₀ ^^ w[m₀]`: when `w[m] = w[m₀] = w[a] = 0`, `tr uObs₀ = 0`!
              rcases huObs₀_shape with ⟨p, hp⟩ | hD
              · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true {a, m, m₀} p
                  (by have := Finset.card_insert_le a {m, m₀}; have := Finset.card_le_two (a := m) (b := m₀); omega)
                  (fun q hq => by
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact ha5
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact hm5
                    · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
                have hw := hval1 w
                rw [his1, hR, boolBin_true, hL w, hg0', boolBin_true, hp w,
                  hlow a (Finset.mem_insert_self a _),
                  hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                  hp1] at hw
                exact Bool.noConfusion hw
              · cases hD with
                | const b hb =>
                  have h0 := hval1 0#64
                  have h1 := hval1 (BitVec.twoPow 64 a.val)
                  simp only [his1, hR, boolBin_true, hL, hg0', hb, BitVec.getLsbD_zero,
                    twoPow_getLsbD, decide_true, decide_eq_false hma, decide_eq_false hm₀a,
                    Bool.false_xor, Bool.xor_false] at h0 h1
                  rw [← h0] at h1; exact Bool.noConfusion h1
                | xor2 p q hpq =>
                  by_cases hpq' : p = q
                  · subst hpq'
                    have hw := hval1 (BitVec.twoPow 64 a.val)
                    simp only [his1, hR, boolBin_true, hL, hg0', hpq, Bool.xor_self,
                      twoPow_getLsbD, decide_true, decide_eq_false hma, decide_eq_false hm₀a] at hw
                    exact Bool.noConfusion hw
                  · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor {a, m, m₀} p q
                      (by have := Finset.card_insert_le a {m, m₀}; have := Finset.card_le_two (a := m) (b := m₀); omega)
                      (fun r hr => by
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact ha5
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact hm5
                        · rw [Finset.mem_singleton.mp hr]; exact hm₀5) hpq'
                    have hw := hval1 w
                    rw [his1, hR, boolBin_true, hL w, hg0', boolBin_true, hpq w,
                      hlow a (Finset.mem_insert_self a _),
                      hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                      hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                      Bool.false_xor, Bool.xor_false] at hw
                    exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
                | and2 p q hpq =>
                  obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and {a, m, m₀} p q
                    (by have := Finset.card_insert_le a {m, m₀}; have := Finset.card_le_two (a := m) (b := m₀); omega)
                    (fun r hr => by
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact ha5
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact hm5
                      · rw [Finset.mem_singleton.mp hr]; exact hm₀5)
                  have hw := hval1 w
                  rw [his1, hR, boolBin_true, hL w, hg0', boolBin_true, hpq w,
                    hlow a (Finset.mem_insert_self a _),
                    hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                    hp1, hq1] at hw
                  exact Bool.noConfusion hw
          · exact hkill_gf_xor_r0 G₁.rhs hRng fun w => by
              simpa [his1, hL, boolBin_true, Bool.xor_comm] using hval1 w
          · cases isXor₀
            · have hw := hval1 (BitVec.twoPow 64 a.val)
              simp only [his1, hL, boolBin_true, hR, hg0', boolBin_false, twoPow_getLsbD,
                decide_true, decide_eq_false hm'a, decide_eq_false hm₀a, Bool.and_false,
                Bool.xor_false] at hw
              exact Bool.noConfusion hw
            · rcases huObs₀_shape with ⟨p, hp⟩ | hD
              · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true {a, m', m₀} p
                  (by have := Finset.card_insert_le a {m', m₀}; have := Finset.card_le_two (a := m') (b := m₀); omega)
                  (fun q hq => by
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact ha5
                    rcases Finset.mem_insert.mp hq with rfl | hq
                    · exact hm'5
                    · rw [Finset.mem_singleton.mp hq]; exact hm₀5)
                have hw := hval1 w
                rw [his1, hL, boolBin_true, hR w, hg0', boolBin_true, hp w,
                  hlow a (Finset.mem_insert_self a _),
                  hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                  hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                  hp1] at hw
                exact Bool.noConfusion hw
              · cases hD with
                | const b hb =>
                  have h0 := hval1 0#64
                  have h1 := hval1 (BitVec.twoPow 64 a.val)
                  simp only [his1, hL, boolBin_true, hR, hg0', hb, BitVec.getLsbD_zero,
                    twoPow_getLsbD, decide_true, decide_eq_false hm'a, decide_eq_false hm₀a,
                    Bool.xor_false] at h0 h1
                  rw [← h0] at h1; exact Bool.noConfusion h1
                | xor2 p q hpq =>
                  by_cases hpq' : p = q
                  · subst hpq'
                    have hw := hval1 (BitVec.twoPow 64 a.val)
                    simp only [his1, hL, boolBin_true, hR, hg0', hpq, Bool.xor_self,
                      twoPow_getLsbD, decide_true, decide_eq_false hm'a, decide_eq_false hm₀a] at hw
                    exact Bool.noConfusion hw
                  · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor {a, m', m₀} p q
                      (by have := Finset.card_insert_le a {m', m₀}; have := Finset.card_le_two (a := m') (b := m₀); omega)
                      (fun r hr => by
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact ha5
                        rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact hm'5
                        · rw [Finset.mem_singleton.mp hr]; exact hm₀5) hpq'
                    have hw := hval1 w
                    rw [his1, hL, boolBin_true, hR w, hg0', boolBin_true, hpq w,
                      hlow a (Finset.mem_insert_self a _),
                      hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                      hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                      Bool.xor_false, Bool.xor_false] at hw
                    exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
                | and2 p q hpq =>
                  obtain ⟨w, hlow, hp1, hq1⟩ := I.hobs.highBits_zero_obs_and {a, m', m₀} p q
                    (by have := Finset.card_insert_le a {m', m₀}; have := Finset.card_le_two (a := m') (b := m₀); omega)
                    (fun r hr => by
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact ha5
                      rcases Finset.mem_insert.mp hr with rfl | hr
                      · exact hm'5
                      · rw [Finset.mem_singleton.mp hr]; exact hm₀5)
                  have hw := hval1 w
                  rw [his1, hL, boolBin_true, hR w, hg0', boolBin_true, hpq w,
                    hlow a (Finset.mem_insert_self a _),
                    hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                    hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                    hp1, hq1] at hw
                  exact Bool.noConfusion hw
          · exact not_const_highBit a false fun w => by
              simpa [his1, hL, hR, boolBin_true, Bool.xor_self] using hval1 w
      · -- `G_g = 1`, `G_c = G_o = 0`, `G_m = 2`!
        have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
        have hGc0 : (gatesOf I.c .const).card = 0 := by omega
        have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
        have hObs_in : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            wireClass I.c u = .obs → ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hu => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨p, rfl⟩
          · rw [wireClass_natAdd] at hu; simp at hu
          · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hu) (Finset.notMem_empty k)
        obtain ⟨i₀, hi₀⟩ := hObs_in uObs₀ huObs₀
        have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
            boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
          rw [hg0, hi₀, I.tr_obs]
        have hclear : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, wireClass I.c u = .guess →
            ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ a ∉ S ∧ (∀ k ∈ S, 5 ≤ k.val) ∧
              ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w u = false := fun u hu => by
          obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
            h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl u hu
          refine ⟨S, by omega, fun haS' => ?_, fun k hk => h5 k (fun h => by
              have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this), hZ⟩
          have := (mem_outputsOf.mp (hSsub haS')).symm.trans (mem_outputsOf.mp haS); simp at this
        obtain ⟨S₀, hS₀c, haS₀, hS₀h, hZ₀⟩ := hclear uGuess₀ huGuess₀
        have harg1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k, u = .gate k → k < r₁) →
            (∃ p : Fin 64, u = .input (Fin.castAdd _ p)) ∨
            (wireClass I.c u = .guess) ∨
            u = .gate r₀ := fun u hult => by
          cases hcu : wireClass I.c u with
          | mk ho hg =>
            cases ho <;> cases hg
            · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
              · rw [wireClass_castAdd] at hcu; simp at hcu
              · rw [wireClass_natAdd] at hcu; simp at hcu
              · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr hcu) (Finset.notMem_empty k)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (hObs_in u hcu)
            · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
              · rw [wireClass_castAdd] at hcu; simp at hcu
              · rw [wireClass_natAdd] at hcu; simp at hcu
              · have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) :=
                  hGmix_pair ▸ mem_gatesOf.mpr hcu
                rcases Finset.mem_insert.mp hqM with rfl | hq1
                · exact Or.inr (Or.inr rfl)
                · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
        have hkill_and_guess : ∀ u (Y : u64 → Bool), wireClass I.c u = .guess →
            (∀ w, w.getLsbD a.val = (I.tr w u && Y w)) → False := fun u Y hu heq => by
          obtain ⟨S, _, haS, _, hZ⟩ := hclear u hu
          have hw := heq (BitVec.twoPow 64 a.val)
          have hZ0 : I.tr (BitVec.twoPow 64 a.val) u = false := hZ _ fun k hk => by
            rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS hk)]
          rw [hZ0, Bool.false_and, twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
          exact Bool.noConfusion hw
        have hkill_eq_r0 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False := fun heq =>
          I.hobs.obs_bin_zeroOnLow_ne_highBit ha5 isXor₀ (fun w => I.tr w uGuess₀) S₀
            (by omega) hS₀h hZ₀ fun w => (heq w).trans (hg0' w)
        have hkill_r0_xor_obs : ∀ (p : Fin 64),
            (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ (I.obs w).getLsbD p.val)) → False :=
          fun p heq => by
            cases isXor₀
            · obtain ⟨w, hlow, hp1⟩ := I.hobs.highBits_zero_obs_true (insert a S₀) p
                ((Finset.card_insert_le a S₀).trans (by omega))
                (fun k hk => by rcases Finset.mem_insert.mp hk with rfl | hk
                                · exact ha5
                                · exact hS₀h k hk)
              have hw := heq w
              rw [hg0', boolBin_false, hZ₀ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
                hlow a (Finset.mem_insert_self a _), hp1, Bool.and_false, Bool.false_xor] at hw
              exact Bool.noConfusion hw
            · by_cases hp : i₀ = p
              · subst hp
                have hw := heq (BitVec.twoPow 64 a.val)
                have hZ0 : I.tr (BitVec.twoPow 64 a.val) uGuess₀ = false := hZ₀ _ fun k hk => by
                  rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₀ hk)]
                rw [hg0', boolBin_true, hZ0, Bool.xor_false, Bool.xor_self,
                  twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
                exact Bool.noConfusion hw
              · obtain ⟨w, hlow, hne⟩ := I.hobs.highBits_zero_obs_xor (insert a S₀) i₀ p
                  ((Finset.card_insert_le a S₀).trans (by omega))
                  (fun k hk => by rcases Finset.mem_insert.mp hk with rfl | hk
                                  · exact ha5
                                  · exact hS₀h k hk) hp
                have hw := heq w
                rw [hg0', boolBin_true, hZ₀ w (fun k hk => hlow k (Finset.mem_insert_of_mem hk)),
                  hlow a (Finset.mem_insert_self a _), Bool.xor_false] at hw
                exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
        have hkill_r0_xor_guess : ∀ u, wireClass I.c u = .guess →
            (∀ w, w.getLsbD a.val = (I.tr w (.gate r₀) ^^ I.tr w u)) → False := fun u hu heq => by
          obtain ⟨S₁, hS₁c, haS₁, hS₁h, hZ₁⟩ := hclear u hu
          cases isXor₀
          · have hw := heq (BitVec.twoPow 64 a.val)
            have h0 : I.tr (BitVec.twoPow 64 a.val) uGuess₀ = false := hZ₀ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₀ hk)]
            have h1 : I.tr (BitVec.twoPow 64 a.val) u = false := hZ₁ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₁ hk)]
            rw [hg0', boolBin_false, h0, h1, Bool.and_false, Bool.xor_false,
              twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true (insert a (S₀ ∪ S₁)) i₀
              ((Finset.card_insert_le a _).trans (by have := Finset.card_union_le S₀ S₁; omega))
              (fun k hk => by
                rcases Finset.mem_insert.mp hk with rfl | hk
                · exact ha5
                rcases Finset.mem_union.mp hk with hk | hk
                · exact hS₀h k hk
                · exact hS₁h k hk)
            have hw := heq w
            rw [hg0', boolBin_true,
              hZ₀ w (fun k hk => hlow k (Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))),
              hZ₁ w (fun k hk => hlow k (Finset.mem_insert_of_mem (Finset.mem_union_right _ hk))),
              hlow a (Finset.mem_insert_self a _), hi₀1] at hw
            exact Bool.noConfusion hw
        cases his1 : G₁.isXor
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨p, hL⟩ | hL | hL
          · exact I.hobs.obs_and_ne_highBit p a ha5 (fun w => I.tr w G₁.rhs) fun w => by
              simpa [his1, hL, boolBin_false, I.tr_obs] using (hval1 w).symm
          · exact hkill_and_guess G₁.lhs (fun w => I.tr w G₁.rhs) hL fun w => by
              simpa [his1, boolBin_false] using hval1 w
          · rcases harg1 G₁.rhs G₁.rhs_lt with ⟨q, hR⟩ | hR | hR
            · exact I.hobs.obs_and_ne_highBit q a ha5 (fun w => I.tr w G₁.lhs) fun w => by
                simpa [his1, hR, boolBin_false, I.tr_obs, Bool.and_comm] using (hval1 w).symm
            · exact hkill_and_guess G₁.rhs (fun w => I.tr w G₁.lhs) hR fun w => by
                simpa [his1, boolBin_false, Bool.and_comm] using hval1 w
            · exact hkill_eq_r0 fun w => by
                simpa [his1, hL, hR, boolBin_false, Bool.and_self] using hval1 w
        · rcases harg1 G₁.lhs G₁.lhs_lt with ⟨p, hL⟩ | hL | hL <;>
            rcases harg1 G₁.rhs G₁.rhs_lt with ⟨q, hR⟩ | hR | hR
          · exact I.hobs.obs_xor_obs_ne_highBit p q a ha5 fun w => by
              simpa [his1, hL, hR, boolBin_true, I.tr_obs] using (hval1 w).symm
          · obtain ⟨S₁, hS₁c, _, hS₁h, hZ₁⟩ := hclear G₁.rhs hR
            exact I.hobs.obs_bin_zeroOnLow_ne_highBit ha5 true (fun w => I.tr w G₁.rhs) S₁
              (by omega) hS₁h hZ₁ fun w => by simpa [his1, hL, boolBin_true, I.tr_obs] using hval1 w
          · exact hkill_r0_xor_obs p fun w => by
              simpa [his1, hL, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval1 w
          · obtain ⟨S₁, hS₁c, _, hS₁h, hZ₁⟩ := hclear G₁.lhs hL
            exact I.hobs.obs_bin_zeroOnLow_ne_highBit ha5 true (fun w => I.tr w G₁.lhs) S₁
              (by omega) hS₁h hZ₁ fun w => by
                simpa [his1, hR, boolBin_true, I.tr_obs, Bool.xor_comm] using hval1 w
          · obtain ⟨S₁, _, haS₁, _, hZ₁⟩ := hclear G₁.lhs hL
            obtain ⟨S₂, _, haS₂, _, hZ₂⟩ := hclear G₁.rhs hR
            have hw := hval1 (BitVec.twoPow 64 a.val)
            have h1 : I.tr (BitVec.twoPow 64 a.val) G₁.lhs = false := hZ₁ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₁ hk)]
            have h2 : I.tr (BitVec.twoPow 64 a.val) G₁.rhs = false := hZ₂ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact haS₂ hk)]
            rw [his1, boolBin_true, h1, h2, Bool.xor_false, twoPow_getLsbD, decide_eq_true (rfl : a = a)] at hw
            exact Bool.noConfusion hw
          · exact hkill_r0_xor_guess G₁.lhs hL fun w => by
              simpa [his1, hR, boolBin_true, Bool.xor_comm] using hval1 w
          · exact hkill_r0_xor_obs q fun w => by
              simpa [his1, hL, hR, boolBin_true, I.tr_obs] using hval1 w
          · exact hkill_r0_xor_guess G₁.rhs hR fun w => by
              simpa [his1, hL, boolBin_true] using hval1 w
          · exact not_const_highBit a false fun w => by
              simpa [his1, hL, hR, boolBin_true, Bool.xor_self] using hval1 w

/-! ### Shared helpers for `OneSlack` and `TwoSlack` -/

/-- The seed `allOnes ^^^ 2^a` has every bit set except bit `a`. -/
lemma allOnesXorTwoPow_getLsbD (a x : Fin 64) :
    (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD x.val = decide (x ≠ a) := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, x.isLt, decide_true, twoPow_getLsbD,
    Bool.true_xor]
  by_cases hxa : x = a <;> simp [hxa]

lemma digitBits_forbid_pair_of_allTrue (rs : List ℕ) (M : ℕ)
    (J : Finset (Fin (digitWidth rs))) (hle : rs.prod ≤ 2 ^ (M + 2))
    (hcard : J.card = M) (hW : M + 2 < digitWidth rs)
    {α β : Fin (digitWidth rs)} (hα : α ∉ J) (hβ : β ∉ J) (hαβ : α ≠ β) :
    ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
      ¬ (digitBits rs g α = true ∧ digitBits rs g β = true) := by
  intro g hg ⟨h1, h2⟩
  let S : Finset (Fin (digitWidth rs)) := insert α (insert β J)
  have hScard : S.card = M + 2 := by
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hαβ, hα⟩),
      Finset.card_insert_of_notMem hβ, hcard]
  have hSall : ∀ j ∈ S, digitBits rs g j = true := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h1
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h2
    · exact hg j hj
  have hgt := (digitBits_allTrue_bound rs S g hSall).2 (by omega)
  rw [hScard] at hgt
  omega

/-- A wire expression relative to a high target bit `b` (`5 ≤ b.val`), used to discharge
`w[b] = boolBin isXor (f w) (g w)` uniformly across `OneSlack` and `TwoSlack`. -/
inductive LinTerm (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop
  | const (c : Bool) : (∀ w, f w = c) → LinTerm obs b f
  | obsBit (p : Fin 64) : (∀ w, f w = (obs w).getLsbD p.val) → LinTerm obs b f
  | obsXor (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) → LinTerm obs b f
  | obsAnd (p q : Fin 64) :
      (∀ w, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) → LinTerm obs b f
  | seedZero (S : Finset (Fin 64)) :
      S.card ≤ 2 → b ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → LinTerm obs b f
  | seed1XorObs (a p : Fin 64) :
      5 ≤ a.val → a ≠ b →
      (∀ w, f w = (w.getLsbD a.val ^^ (obs w).getLsbD p.val)) → LinTerm obs b f

lemma linTerm_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) {f : u64 → Bool} (hf : LinTerm obs b f)
    (heq : ∀ w : u64, w.getLsbD b.val = f w) : False := by
  cases hf with
  | const c hc => exact not_const_highBit b c fun w => (heq w).trans (hc w)
  | obsBit p hp =>
    exact affine1_ne_highBit hobs p b false hb5 fun w => by rw [heq w, hp w, Bool.xor_false]
  | obsXor p q hpq =>
    exact affine2_ne_highBit hobs p q b false hb5 fun w => by rw [heq w, hpq w, Bool.xor_false]
  | obsAnd p q hpq =>
    exact hobs.obs_and_ne_highBit p b hb5 (fun w => (obs w).getLsbD q.val)
      fun w => ((heq w).trans (hpq w)).symm
  | seedZero S _ hbS _ hZ =>
    have hw := heq (BitVec.twoPow 64 b.val)
    rw [hZ _ (fun x hx => by
      rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]),
      twoPow_getLsbD, decide_eq_true (rfl : b = b)] at hw
    exact Bool.noConfusion hw
  | seed1XorObs a p ha5 _ hap =>
    exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
      rw [heq w, hap w, boolBin_true, Bool.xor_comm]

lemma linTerm_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b : Fin 64} (hb5 : 5 ≤ b.val) (isXor : Bool) {f g : u64 → Bool}
    (hf : LinTerm obs b f) (hg : LinTerm obs b g)
    (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False := by
  have hAnd : ∀ {u v : u64 → Bool}, LinTerm obs b u →
      (∀ w, w.getLsbD b.val = (u w && v w)) → (∀ w, u w = true) ∨ False := by
    intro u v hu huv
    cases hu with
    | const c hc =>
      cases c
      · exact Or.inr (not_const_highBit b false fun w => by rw [huv w, hc w, Bool.false_and])
      · exact Or.inl hc
    | obsBit p hp => exact Or.inr (hobs.obs_and_ne_highBit p b hb5 v fun w => by rw [huv w, hp w])
    | obsXor p q hpq =>
      exact Or.inr (obs_xor_obs_and_ne_highBit hobs p q b hb5 v fun w => by rw [huv w, hpq w])
    | obsAnd p q hpq =>
      exact Or.inr (hobs.obs_and_ne_highBit p b hb5 (fun w => (obs w).getLsbD q.val && v w)
        fun w => by rw [huv w, hpq w, Bool.and_assoc])
    | seedZero S _ hbS _ hZ =>
      right
      have hw := huv (BitVec.twoPow 64 b.val)
      rw [hZ _ (fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]),
        Bool.false_and, twoPow_getLsbD, decide_eq_true (rfl : b = b)] at hw
      exact Bool.noConfusion hw
    | seed1XorObs a p ha5 _ hap =>
      right
      obtain ⟨w, hhigh, hp1⟩ := hobs.highBits_one_obs_true {b, a} p Finset.card_le_two
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                        · exact hb5
                        · rw [Finset.mem_singleton.mp hx]; exact ha5)
      have hw := huv w
      rw [hap w, hhigh b (Finset.mem_insert_self b _),
        hhigh a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp1,
        Bool.xor_self, Bool.false_and] at hw
      exact Bool.noConfusion hw
  have hZeroFalse : ∀ (S : Finset (Fin 64)), b ∉ S →
      (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = false) → False :=
    fun S hbS h0 => by
      have hw := h0 (BitVec.twoPow 64 b.val) fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]
      rw [twoPow_getLsbD, decide_eq_true (rfl : b = b)] at hw
      exact Bool.noConfusion hw
  have hZeroConst : ∀ (S : Finset (Fin 64)) (c : Bool), b ∉ S →
      (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = c) → False :=
    fun S c hbS hc => by
      have h0 := hc 0#64 (fun _ _ => BitVec.getLsbD_zero)
      have h1 := hc (BitVec.twoPow 64 b.val) fun x hx => by
        rw [twoPow_getLsbD, decide_eq_false (fun h => by subst h; exact hbS hx)]
      rw [BitVec.getLsbD_zero] at h0
      rw [twoPow_getLsbD, decide_eq_true (rfl : b = b)] at h1
      rw [← h0] at h1; exact Bool.noConfusion h1
  have hZeroObs : ∀ (S : Finset (Fin 64)) (p : Fin 64), S.card ≤ 4 →
      (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD b.val = (obs w).getLsbD p.val) →
      False := fun S p hSc hSh h0 => by
    obtain ⟨w, hlow, hp1⟩ := hobs.highBits_zero_obs_true (insert b S) p
      ((Finset.card_insert_le b S).trans (by omega))
      (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                      · exact hb5
                      · exact hSh x hx)
    have hw := h0 w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
    rw [hlow b (Finset.mem_insert_self b _), hp1] at hw
    exact Bool.noConfusion hw
  have hZeroXor2 : ∀ (S : Finset (Fin 64)) (p q : Fin 64), S.card ≤ 2 → b ∉ S →
      (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) →
        w.getLsbD b.val = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) → False :=
    fun S p q hSc hbS hSh h0 => by
      by_cases hpq : p = q
      · subst hpq
        exact hZeroFalse S hbS fun w hw => by simpa [Bool.xor_self] using h0 w hw
      · obtain ⟨w, hlow, hne⟩ := hobs.highBits_zero_obs_xor (insert b S) p q
          ((Finset.card_insert_le b S).trans (by omega))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact hb5
                          · exact hSh x hx) hpq
        have hw := h0 w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
        rw [hlow b (Finset.mem_insert_self b _)] at hw
        exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
  have hZeroAnd2 : ∀ (S : Finset (Fin 64)) (p q : Fin 64), S.card ≤ 2 →
      (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) →
        w.getLsbD b.val = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) → False :=
    fun S p q hSc hSh h0 => by
      obtain ⟨w, hlow, hp1, hq1⟩ := hobs.highBits_zero_obs_and (insert b S) p q
        ((Finset.card_insert_le b S).trans (by omega))
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                        · exact hb5
                        · exact hSh x hx)
      have hw := h0 w fun x hx => hlow x (Finset.mem_insert_of_mem hx)
      rw [hlow b (Finset.mem_insert_self b _), hp1, hq1] at hw
      exact Bool.noConfusion hw
  have hSeed1XorObsAnd : ∀ (a p q r : Fin 64), 5 ≤ a.val → a ≠ b →
      (∀ w, w.getLsbD b.val = ((w.getLsbD a.val ^^ (obs w).getLsbD p.val) ^^
        ((obs w).getLsbD q.val && (obs w).getLsbD r.val))) → False := fun a p q r ha5 hab h0 => by
    by_cases hpq : p = q
    · subst hpq
      by_cases hpr : p = r
      · subst hpr
        exact hZeroFalse {a} (by simpa using hab.symm) fun w hw => by
          have := h0 w; rw [hw a (Finset.mem_singleton_self a), Bool.false_xor, Bool.and_self,
            Bool.xor_self] at this; exact this
      · obtain ⟨w, hlow, hp1, hr0⟩ := hobs.highBits_zero_obs_true_false {b, a} p r
          Finset.card_le_two
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact hb5
                          · rw [Finset.mem_singleton.mp hx]; exact ha5) hpr
        have hw := h0 w
        rw [hlow b (Finset.mem_insert_self b _),
          hlow a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp1, hr0] at hw
        exact Bool.noConfusion hw
    · obtain ⟨w, hlow, hp1, hq0⟩ := hobs.highBits_zero_obs_true_false {b, a} p q
        Finset.card_le_two
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                        · exact hb5
                        · rw [Finset.mem_singleton.mp hx]; exact ha5) hpq
      have hw := h0 w
      rw [hlow b (Finset.mem_insert_self b _),
        hlow a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp1, hq0] at hw
      exact Bool.noConfusion hw
  have hSeed1XorObsXor : ∀ (a p q r : Fin 64), 5 ≤ a.val →
      (∀ w, w.getLsbD b.val = ((w.getLsbD a.val ^^ (obs w).getLsbD p.val) ^^
        ((obs w).getLsbD q.val ^^ (obs w).getLsbD r.val))) → False := fun a p q r ha5 h0 => by
    by_cases h1 : p = q
    · subst h1
      exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
        rw [h0 w, boolBin_true]
        exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ (y ^^ z)) = (z ^^ x)) _ _ _
    by_cases h2 : p = r
    · subst h2
      exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
        rw [h0 w, boolBin_true]
        exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ (z ^^ y)) = (z ^^ x)) _ _ _
    by_cases h3 : q = r
    · subst h3
      exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
        rw [h0 w, boolBin_true]
        exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ (z ^^ z)) = (y ^^ x)) _ _ _
    obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits b a p q r hb5 ha5 h1 h2 h3
    apply hw
    rw [h0 w]
    exact (by decide : ∀ x y z u : Bool, (((x ^^ y) ^^ (z ^^ u)) ^^ x) = (y ^^ z ^^ u)) _ _ _ _
  have hSeed1XorConst : ∀ (a p : Fin 64) (c : Bool), 5 ≤ a.val →
      (∀ w, w.getLsbD b.val = ((w.getLsbD a.val ^^ (obs w).getLsbD p.val) ^^ c)) → False :=
    fun a p c ha5 h0 => by
      cases c
      · exact hobs.obs_bin_seedBit_impossible hb5 ha5 true fun w => by
          rw [h0 w, Bool.xor_false, boolBin_true, Bool.xor_comm]
      · obtain ⟨w, hlow, hp0⟩ := hobs.highBits_zero_obs_false {b, a} p
          (Finset.card_le_two.trans (by decide))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact hb5
                          · rw [Finset.mem_singleton.mp hx]; exact ha5)
        have hw := h0 w
        rw [hlow b (Finset.mem_insert_self b _),
          hlow a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)), hp0] at hw
        exact Bool.noConfusion hw
  cases isXor
  · rcases hAnd hf (fun w => by simpa [boolBin_false] using heq w) with hf1 | hF
    · exact linTerm_ne_highBit hobs hb5 hg fun w => by
        rw [heq w, boolBin_false, hf1 w, Bool.true_and]
    · exact hF
  · cases hf with
    | const c₁ hc₁ =>
      cases hg with
      | const c₂ hc₂ =>
        exact not_const_highBit b (c₁ ^^ c₂) fun w => by rw [heq w, boolBin_true, hc₁ w, hc₂ w]
      | obsBit p hp =>
        exact affine1_ne_highBit hobs p b c₁ hb5 fun w => by
          rw [heq w, boolBin_true, hc₁ w, hp w, Bool.xor_comm]
      | obsXor p q hpq =>
        exact affine2_ne_highBit hobs p q b c₁ hb5 fun w => by
          rw [heq w, boolBin_true, hc₁ w, hpq w, Bool.xor_comm]
      | obsAnd p q hpq =>
        exact const_xor_and_ne_highBit hobs c₁ p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by rw [heq w, boolBin_true, hc₁ w, hpq w]
      | seedZero S _ hbS _ hZ =>
        exact hZeroConst S c₁ hbS fun w hw => by
          rw [heq w, boolBin_true, hc₁ w, hZ w hw, Bool.xor_false]
      | seed1XorObs a p ha5 _ hap =>
        exact hSeed1XorConst a p c₁ ha5 fun w => by
          rw [heq w, boolBin_true, hc₁ w, hap w, Bool.xor_comm]
    | obsBit p hp =>
      cases hg with
      | const c₂ hc₂ =>
        exact affine1_ne_highBit hobs p b c₂ hb5 fun w => by rw [heq w, boolBin_true, hp w, hc₂ w]
      | obsBit q hq =>
        exact affine2_ne_highBit hobs p q b false hb5 fun w => by
          rw [heq w, boolBin_true, hp w, hq w, Bool.xor_false]
      | obsXor q r hqr =>
        exact affine3_ne_highBit hobs p q r b false hb5 fun w => by
          rw [heq w, boolBin_true, hp w, hqr w, ← Bool.xor_assoc, Bool.xor_false]
      | obsAnd q r hqr =>
        exact obs_xor_and_ne_highBit hobs false p q b hb5
          (fun w => (obs w).getLsbD r.val) fun w => by
            rw [heq w, boolBin_true, hp w, hqr w, Bool.xor_false]
      | seedZero S hSc _ hSh hZ =>
        exact hZeroObs S p (by omega) hSh fun w hw => by
          rw [heq w, boolBin_true, hp w, hZ w hw, Bool.xor_false]
      | seed1XorObs a q ha5 hab haq =>
        exact hZeroXor2 {a} p q (by simp)
          (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
            rw [heq w, boolBin_true, hp w, haq w, hw a (Finset.mem_singleton_self a), Bool.false_xor]
    | obsXor p q hpq =>
      cases hg with
      | const c₂ hc₂ =>
        exact affine2_ne_highBit hobs p q b c₂ hb5 fun w => by
          rw [heq w, boolBin_true, hpq w, hc₂ w]
      | obsBit r hr =>
        exact affine3_ne_highBit hobs p q r b false hb5 fun w => by
          rw [heq w, boolBin_true, hpq w, hr w, Bool.xor_false]
      | obsXor r s hrs =>
        exact affine4_ne_highBit hobs p q r s b false hb5 fun w => by
          rw [heq w, boolBin_true, hpq w, hrs w, ← Bool.xor_assoc, Bool.xor_false]
      | obsAnd r s hrs =>
        exact obs_xor_obs_xor_and_ne_highBit hobs p q r b hb5
          (fun w => (obs w).getLsbD s.val) fun w => by rw [heq w, boolBin_true, hpq w, hrs w]
      | seedZero S hSc hbS hSh hZ =>
        exact hZeroXor2 S p q hSc hbS hSh fun w hw => by
          rw [heq w, boolBin_true, hpq w, hZ w hw, Bool.xor_false]
      | seed1XorObs a r ha5 _ har =>
        exact hSeed1XorObsXor a r p q ha5 fun w => by
          rw [heq w, boolBin_true, hpq w, har w, Bool.xor_comm]
    | obsAnd p q hpq =>
      cases hg with
      | const c₂ hc₂ =>
        exact const_xor_and_ne_highBit hobs c₂ p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hc₂ w, Bool.xor_comm]
      | obsBit r hr =>
        exact obs_xor_and_ne_highBit hobs false r p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hr w, Bool.xor_comm, Bool.xor_false]
      | obsXor r s hrs =>
        exact obs_xor_obs_xor_and_ne_highBit hobs r s p b hb5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hrs w, Bool.xor_comm]
      | obsAnd r s hrs =>
        exact and_xor_and_ne_highBit hobs p r b hb5
          (fun w => (obs w).getLsbD q.val) (fun w => (obs w).getLsbD s.val) fun w => by
            rw [heq w, boolBin_true, hpq w, hrs w]
      | seedZero S hSc _ hSh hZ =>
        exact hZeroAnd2 S p q hSc hSh fun w hw => by
          rw [heq w, boolBin_true, hpq w, hZ w hw, Bool.xor_false]
      | seed1XorObs a r ha5 hab har =>
        exact hSeed1XorObsAnd a r p q ha5 hab fun w => by
          rw [heq w, boolBin_true, hpq w, har w, Bool.xor_comm]
    | seedZero S₁ hS₁c hbS₁ hS₁h hZ₁ =>
      cases hg with
      | const c₂ hc₂ =>
        exact hZeroConst S₁ c₂ hbS₁ fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hc₂ w, Bool.false_xor]
      | obsBit q hq =>
        exact hZeroObs S₁ q (by omega) hS₁h fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hq w, Bool.false_xor]
      | obsXor q r hqr =>
        exact hZeroXor2 S₁ q r hS₁c hbS₁ hS₁h fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hqr w, Bool.false_xor]
      | obsAnd q r hqr =>
        exact hZeroAnd2 S₁ q r hS₁c hS₁h fun w hw => by
          rw [heq w, boolBin_true, hZ₁ w hw, hqr w, Bool.false_xor]
      | seedZero S₂ _ hbS₂ _ hZ₂ =>
        exact hZeroFalse (S₁ ∪ S₂) (by rw [Finset.mem_union, not_or]; exact ⟨hbS₁, hbS₂⟩)
          fun w hw => by
            rw [heq w, boolBin_true,
              hZ₁ w (fun x hx => hw x (Finset.mem_union_left _ hx)),
              hZ₂ w (fun x hx => hw x (Finset.mem_union_right _ hx)), Bool.xor_false]
      | seed1XorObs a q ha5 _ haq =>
        exact hZeroObs (insert a S₁) q ((Finset.card_insert_le a S₁).trans (by omega))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact ha5
                          · exact hS₁h x hx) fun w hw => by
          rw [heq w, boolBin_true,
            hZ₁ w (fun x hx => hw x (Finset.mem_insert_of_mem hx)),
            haq w, hw a (Finset.mem_insert_self a _), Bool.false_xor, Bool.false_xor]
    | seed1XorObs a₁ p ha₁5 ha₁b ha₁p =>
      cases hg with
      | const c₂ hc₂ =>
        exact hSeed1XorConst a₁ p c₂ ha₁5 fun w => by rw [heq w, boolBin_true, ha₁p w, hc₂ w]
      | obsBit q hq =>
        exact hZeroXor2 {a₁} p q (by simp) (by simpa using ha₁b.symm)
          (by simpa using ha₁5) fun w hw => by
            rw [heq w, boolBin_true, ha₁p w, hq w, hw a₁ (Finset.mem_singleton_self a₁), Bool.false_xor]
      | obsXor q r hqr =>
        exact hSeed1XorObsXor a₁ p q r ha₁5 fun w => by rw [heq w, boolBin_true, ha₁p w, hqr w]
      | obsAnd q r hqr =>
        exact hSeed1XorObsAnd a₁ p q r ha₁5 ha₁b fun w => by rw [heq w, boolBin_true, ha₁p w, hqr w]
      | seedZero S₂ hS₂c _ hS₂h hZ₂ =>
        exact hZeroObs (insert a₁ S₂) p ((Finset.card_insert_le a₁ S₂).trans (by omega))
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact ha₁5
                          · exact hS₂h x hx) fun w hw => by
          rw [heq w, boolBin_true,
            ha₁p w, hw a₁ (Finset.mem_insert_self a₁ _),
            hZ₂ w (fun x hx => hw x (Finset.mem_insert_of_mem hx)),
            Bool.false_xor, Bool.xor_false]
      | seed1XorObs a₂ q ha₂5 ha₂b ha₂q =>
        exact hZeroXor2 {a₁, a₂} p q Finset.card_le_two (by simp [ha₁b.symm, ha₂b.symm])
          (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                          · exact ha₁5
                          · rw [Finset.mem_singleton.mp hx]; exact ha₂5) fun w hw => by
          rw [heq w, boolBin_true, ha₁p w, ha₂q w,
            hw a₁ (Finset.mem_insert_self a₁ _),
            hw a₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)),
            Bool.false_xor, Bool.false_xor]

/-! ### Case 3: TwoSlack (`O_g = 56`, `O_o = 5`, `O_m = 3`, `G_m = 3`, `rs.prod ≤ 2 ^ 58`) -/

lemma twoSlack_impossible (I : EvenParityInv) (h : TwoSlack I.toInvCircuit) : False := by
  have hprod := h.prod_le
  have hobsSet := h.obs_eq
  have hmixCard := h.mix_card
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    fun k hk => not_lt.mp (by
      rw [← mem_lowBits, ← hobsSet]
      intro h'; rw [mem_outputsOf.mp h'] at hk; cases hk)
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r => by
    by_contra hno
    push Not at hno
    have h1 := S_mix_card_add_unused_le I.c hinj {r}
      (by rw [hGmix]; exact Finset.subset_univ _)
      (fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno)
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  obtain ⟨c, hoc⟩ := honto r₂
  have ha : 5 ≤ a.val := hge5 a (by rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)])
  have hb : 5 ≤ b.val := hge5 b (by rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)])
  have hc : 5 ≤ c.val := hge5 c (by rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hab : a ≠ b := fun h' => by
    subst h'; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  have hac : a ≠ c := fun h' => by
    subst h'; rw [hoa] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₀, r₂] at this
  have hbc : b ≠ c := fun h' => by
    subst h'; rw [hob] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₁, r₂] at this
  have hM56 : (outputsOf I.c .guess).card = 56 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0c : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    have hobs5 : (outputsOf I.c .obs).card = 5 := by
      rw [hobsSet]; exact card_lowBits (n := 5) (by decide)
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0c hobs5 hmixCard ⊢; omega
  have hJcard : (guessInIndices I.c).card = 56 := by
    rw [card_guessInIndices I.c hinj hGguess, hM56]
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo),
      (fun h' => by rw [h', hoc] at hmo; cases hmo),
      I.digit_of_output hmo⟩
  have hObsXorGuess : ∀ {x : Fin 64}, 5 ≤ x.val → ∀ {i : Fin 64} {j : Fin (digitWidth I.rs)},
      (∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) →
      j ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
    intro x hx i j hval
    have hxor : ∀ o d : Bool, d = ((o ^^ d) ^^ o) := by decide
    refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact hxor _ _⟩
    obtain ⟨m, _, hm5, _, _, _, hm⟩ := hJw j hj
    exact I.hobs.obs_bin_seedBit_impossible hx hm5 true fun w => by rw [hval w, hm w]; rfl
  -- Gate 0: `w[a] = obs[i₀] ^^ digit α₀`, `α₀ ∉ J`
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  have h_gate0_isXor : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
    · rfl
  subst h_gate0_isXor
  obtain ⟨hα₀, h0⟩ := hObsXorGuess ha hg0
  -- Gate 1: must introduce a second non-`J` index `α₁ ≠ α₀`, with either
  -- `digit α₁ = w[b] ^^ obs[i₁]` or `digit α₁ = w[a] ^^ w[b]`!
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg1 : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr₁ (I.env w))
  have hα₁_ex : ∃ α₁ : Fin (digitWidth I.rs), α₁ ∉ guessInIndices I.c ∧ α₁ ≠ α₀ ∧
      ((∃ i₁ : Fin 64, ∀ w, I.digit w α₁ = (w.getLsbD b.val ^^ (I.obs w).getLsbD i₁.val)) ∨
        (∀ w, I.digit w α₁ = (w.getLsbD a.val ^^ w.getLsbD b.val))) := by
    cases hshape₁ with
    | gateGate =>
      exact (highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa]).elim
    | gateObs i =>
      exact (I.hobs.obs_bin_seedBit_impossible hb ha isXor₁ fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]).elim
    | gateGuess j =>
      have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) := fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
      by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, _, _, _, hmb, _, hmw⟩ := hJw j hj
        exact (highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hmw]).elim
      cases isXor₁
      · exact (highBit_ne_bit_and hab (fun w => I.digit w j) hv).elim
      · by_cases hj0 : j = α₀
        · subst hj0
          exact (affine1_ne_highBit I.hobs i₀ b false hb fun w => by
            have hw := hv w; rw [boolBin_true, h0 w] at hw
            rw [hw, Bool.xor_false]
            exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _).elim
        · exact ⟨j, hj, hj0, Or.inr fun w => by
            have hw := hv w; rw [boolBin_true] at hw
            rw [hw]; exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _⟩
    | obsGuess i j =>
      cases isXor₁
      · exact (I.hobs.obs_and_ne_highBit i b hb (fun w => I.digit w j) fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
      · obtain ⟨hj, h1⟩ := hObsXorGuess hb fun w => by
          simpa [boolBin_true, I.tr_obs, I.tr_guess] using hg1 w
        by_cases hj0 : j = α₀
        · subst hj0
          have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
          exact (I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha hb hab fun w =>
            hxor _ _ _ _ ((h0 w).symm.trans (h1 w))).elim
        · exact ⟨j, hj, hj0, Or.inl ⟨i, h1⟩⟩
  obtain ⟨α₁, hα₁, hα₁₀, hα₁_spec⟩ := hα₁_ex
  -- Helper: classify wires `< r₂` when all non-`J` indices are in `{α₀, α₁}`
  have hLin_of_known : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size),
      (∀ k, u = .gate k → k < r₂) →
      (∀ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) →
        j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁) →
      LinTerm I.obs c (fun w => I.tr w u) := fun u hult hjok => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact .obsBit p fun w => I.tr_obs w p
    · rcases hjok j rfl with hj | rfl | rfl
      · obtain ⟨m, _, hm5, _, _, hmc, hm⟩ := hJw j hj
        exact .seedZero {m} (by simp) (by simpa using hmc.symm) (by simpa using hm5) fun w hw => by
          rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]
      · exact .seed1XorObs a i₀ ha hac fun w => by rw [I.tr_guess, h0 w]
      · rcases hα₁_spec with ⟨i₁, h1⟩ | h1
        · exact .seed1XorObs b i₁ hb hbc fun w => by rw [I.tr_guess, h1 w]
        · exact .seedZero {a, b} Finset.card_le_two (by simp [hac.symm, hbc.symm])
            (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                            · exact ha
                            · rw [Finset.mem_singleton.mp hx]; exact hb) fun w hw => by
            rw [I.tr_guess, h1 w, hw a (Finset.mem_insert_self a _),
              hw b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Bool.xor_false]
    · have hqlt : q.val < 2 := hult q rfl
      rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
      · have hqeq : q = r₀ := Fin.ext hq0
        exact .seedZero {a} (by simp) (by simpa using hac.symm) (by simpa using ha) fun w hw => by
          rw [hqeq, I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
      · have hqeq : q = r₁ := Fin.ext hq1
        exact .seedZero {b} (by simp) (by simpa using hbc.symm) (by simpa using hb) fun w hw => by
          rw [hqeq, I.tr_gate_of_output hob w, hw b (Finset.mem_singleton_self b)]
  -- Gate 2 (`I.c.outputs c = .gate r₂`)
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hval2 : ∀ w : u64, w.getLsbD c.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hoc w).symm.trans (G₂.trace_eq (I.env w))
  by_cases hW : digitWidth I.rs ≤ 58
  · have hcompl : ∀ j : Fin (digitWidth I.rs), j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁ := by
      intro j
      by_cases hj : j ∈ guessInIndices I.c
      · exact Or.inl hj
      right
      have hsub : ({α₀, α₁} : Finset (Fin (digitWidth I.rs))) ⊆ (guessInIndices I.c)ᶜ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_compl.mpr hα₀
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_compl.mpr hα₁
      have heq : ({α₀, α₁} : Finset (Fin (digitWidth I.rs))) = (guessInIndices I.c)ᶜ :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hα₁₀.symm, Finset.card_compl, Fintype.card_fin, hJcard]; omega)
      have hjmem : j ∈ ({α₀, α₁} : Finset (Fin (digitWidth I.rs))) :=
        heq ▸ Finset.mem_compl.mpr hj
      rcases Finset.mem_insert.mp hjmem with rfl | hj1
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_singleton.mp hj1)
    exact linTerm_bin_ne_highBit I.hobs hc G₂.isXor
      (hLin_of_known G₂.lhs G₂.lhs_lt fun j _ => hcompl j)
      (hLin_of_known G₂.rhs G₂.rhs_lt fun j _ => hcompl j) hval2
  · -- `digitWidth I.rs ≥ 59`: any two distinct non-`J` bits cannot both be `true` when `∀ j ∈ J, digit j = true`!
    have hWgt : 58 < digitWidth I.rs := by omega
    have hforbid : ∀ {α β : Fin (digitWidth I.rs)}, α ∉ guessInIndices I.c →
        β ∉ guessInIndices I.c → α ≠ β →
        ∀ w : u64, (∀ j ∈ guessInIndices I.c, I.digit w j = true) →
          ¬ (I.digit w α = true ∧ I.digit w β = true) := fun hα hβ hαβ w hw =>
      digitBits_forbid_pair_of_allTrue I.rs 56 (guessInIndices I.c)
        (by rw [hM56] at hprod; exact hprod) hJcard hWgt hα hβ hαβ (I.guess w) hw
    rcases hα₁_spec with ⟨i₁, h1⟩ | h1
    · -- `digit α₀ = w[a] ^^ obs[i₀]` and `digit α₁ = w[b] ^^ obs[i₁]`: killed immediately by `highAll_one_obs_zero_zero`!
      obtain ⟨w, hall, hi₀0, hi₁0⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₁
      refine hforbid hα₀ hα₁ hα₁₀.symm w (fun j hj => ?_) ⟨?_, ?_⟩
      · obtain ⟨m, _, hm5, _, _, _, hm⟩ := hJw j hj
        rw [hm w, hall m hm5]
      · rw [h0 w, hall a ha, hi₀0]; rfl
      · rw [h1 w, hall b hb, hi₁0]; rfl
    · -- `digit α₁ = w[a] ^^ w[b]`: define `w_b = allOnes ^^^ twoPow b` (`digit α₁ = true`, `∀ j ∈ J, digit j = true`)!
      let w_b : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 b.val
      have hw_b_bit : ∀ x : Fin 64, w_b.getLsbD x.val = decide (x ≠ b) := fun x => by
        simp only [w_b, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, x.isLt, decide_true,
          twoPow_getLsbD, Bool.true_xor]
        by_cases hxb : x = b
        · subst hxb; simp
        · simp [hxb]
      have hw_b_J : ∀ j ∈ guessInIndices I.c, I.digit w_b j = true := fun j hj => by
        obtain ⟨m, _, _, _, hmb, _, hm⟩ := hJw j hj
        rw [hm w_b, hw_b_bit m, decide_eq_true hmb]
      have hw_b_α₁ : I.digit w_b α₁ = true := by
        rw [h1 w_b, hw_b_bit a, hw_b_bit b, decide_eq_true hab, decide_eq_false (not_not.mpr rfl)]
        rfl
      have hw_b_zero_other : ∀ γ : Fin (digitWidth I.rs), γ ∉ guessInIndices I.c → γ ≠ α₁ →
          I.digit w_b γ = false := fun γ hγ hγα₁ => by
        cases hdig : I.digit w_b γ
        · rfl
        · exact (hforbid hα₁ hγ hγα₁.symm w_b hw_b_J ⟨hw_b_α₁, hdig⟩).elim
      -- Also `w_bc = allOnes ^^^ twoPow b ^^^ twoPow c` (still `∀ j ∈ J, digit j = true`, `digit α₁ = true`, `w[c] = false`)!
      let w_bc : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 b.val ^^^ BitVec.twoPow 64 c.val
      have hw_bc_bit : ∀ x : Fin 64, w_bc.getLsbD x.val = decide (x ≠ b ∧ x ≠ c) := fun x => by
        simp only [w_bc, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, x.isLt, decide_true,
          twoPow_getLsbD, Bool.true_xor]
        by_cases hxb : x = b
        · subst hxb; simp [hbc]
        · by_cases hxc : x = c
          · subst hxc; simp [hxb]
          · simp [hxb, hxc]
      have hw_bc_J : ∀ j ∈ guessInIndices I.c, I.digit w_bc j = true := fun j hj => by
        obtain ⟨m, _, _, _, hmb, hmc, hm⟩ := hJw j hj
        rw [hm w_bc, hw_bc_bit m, decide_eq_true ⟨hmb, hmc⟩]
      have hw_bc_α₁ : I.digit w_bc α₁ = true := by
        rw [h1 w_bc, hw_bc_bit a, hw_bc_bit b, decide_eq_true ⟨hab, hac⟩,
          decide_eq_false (fun h' => h'.1 rfl)]
        rfl
      have hw_bc_zero_other : ∀ γ : Fin (digitWidth I.rs), γ ∉ guessInIndices I.c → γ ≠ α₁ →
          I.digit w_bc γ = false := fun γ hγ hγα₁ => by
        cases hdig : I.digit w_bc γ
        · rfl
        · exact (hforbid hα₁ hγ hγα₁.symm w_bc hw_bc_J ⟨hw_bc_α₁, hdig⟩).elim
      -- Now kill any gate `r₂` that uses a fresh `α₂ ∉ J ∪ {α₀, α₁}`!
      have hkill_fresh : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size) (α₂ : Fin (digitWidth I.rs)),
          (∀ k, u = .gate k → k < r₂) → α₂ ∉ guessInIndices I.c → α₂ ≠ α₀ → α₂ ≠ α₁ →
          (∀ w, w.getLsbD c.val = boolBin G₂.isXor (I.tr w u) (I.digit w α₂)) → False := by
        intro u α₂ hult hα₂ hα₂₀ hα₂₁ heq
        cases his2 : G₂.isXor
        · have hw := heq w_b
          rw [his2, boolBin_false, hw_b_zero_other α₂ hα₂ hα₂₁, Bool.and_false,
            hw_b_bit c, decide_eq_true hbc.symm] at hw
          exact Bool.noConfusion hw
        · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
          · -- `digit α₂ = w[c] ^^ obs[p]`: killed by `highAll_one_obs_zero_zero i₀ p`!
            obtain ⟨w, hall, hi₀0, hp0⟩ := I.hobs.highAll_one_obs_zero_zero i₀ p
            refine hforbid hα₀ hα₂ hα₂₀.symm w (fun j' hj' => ?_) ⟨?_, ?_⟩
            · obtain ⟨m, _, hm5, _, _, _, hm⟩ := hJw j' hj'
              rw [hm w, hall m hm5]
            · rw [h0 w, hall a ha, hi₀0]; rfl
            · have hw := heq w
              rw [his2, boolBin_true, I.tr_obs, hall c hc, hp0, Bool.false_xor] at hw
              exact hw.symm
          · by_cases hj : j ∈ guessInIndices I.c
            · have hw := heq w_bc
              rw [his2, boolBin_true, I.tr_guess, hw_bc_J j hj, hw_bc_zero_other α₂ hα₂ hα₂₁,
                Bool.xor_false, hw_bc_bit c, decide_eq_false (fun h' => h'.2 rfl)] at hw
              exact Bool.noConfusion hw
            · by_cases hj1 : j = α₁
              · subst hj1
                have hw := heq w_bc
                rw [his2, boolBin_true, I.tr_guess, hw_bc_α₁, hw_bc_zero_other α₂ hα₂ hα₂₁,
                  Bool.xor_false, hw_bc_bit c, decide_eq_false (fun h' => h'.2 rfl)] at hw
                exact Bool.noConfusion hw
              · have hw := heq w_b
                rw [his2, boolBin_true, I.tr_guess, hw_b_zero_other j hj hj1,
                  hw_b_zero_other α₂ hα₂ hα₂₁, Bool.xor_false,
                  hw_b_bit c, decide_eq_true hbc.symm] at hw
                exact Bool.noConfusion hw
          · have hqlt : q.val < 2 := hult q rfl
            rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
            · have hqeq : q = r₀ := Fin.ext hq0
              have hw := heq w_bc
              rw [his2, boolBin_true, hqeq, I.tr_gate_of_output hoa w_bc, hw_bc_bit a,
                decide_eq_true ⟨hab, hac⟩, hw_bc_zero_other α₂ hα₂ hα₂₁, Bool.xor_false,
                hw_bc_bit c, decide_eq_false (fun h' => h'.2 rfl)] at hw
              exact Bool.noConfusion hw
            · have hqeq : q = r₁ := Fin.ext hq1
              have hw := heq w_b
              rw [his2, boolBin_true, hqeq, I.tr_gate_of_output hob w_b, hw_b_bit b,
                decide_eq_false (not_not.mpr rfl), hw_b_zero_other α₂ hα₂ hα₂₁, Bool.xor_false,
                hw_b_bit c, decide_eq_true hbc.symm] at hw
              exact Bool.noConfusion hw
      by_cases hL : ∀ j : Fin (digitWidth I.rs), G₂.lhs = .input (Fin.natAdd 64 j) →
          j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁
      · by_cases hR : ∀ j : Fin (digitWidth I.rs), G₂.rhs = .input (Fin.natAdd 64 j) →
            j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁
        · exact linTerm_bin_ne_highBit I.hobs hc G₂.isXor
            (hLin_of_known G₂.lhs G₂.lhs_lt hL)
            (hLin_of_known G₂.rhs G₂.rhs_lt hR) hval2
        · push Not at hR
          obtain ⟨α₂, hRα₂, hα₂, hα₂₀, hα₂₁⟩ := hR
          exact hkill_fresh G₂.lhs α₂ G₂.lhs_lt hα₂ hα₂₀ hα₂₁ fun w => by
            simpa [hRα₂, I.tr_guess] using hval2 w
      · push Not at hL
        obtain ⟨α₂, hLα₂, hα₂, hα₂₀, hα₂₁⟩ := hL
        exact hkill_fresh G₂.rhs α₂ G₂.rhs_lt hα₂ hα₂₀ hα₂₁ fun w => by
          simpa [hLα₂, I.tr_guess, boolBin_comm] using hval2 w

/-! ### Case 2b: OneSlack (`O_g = 57`, `O_o + O_m = 7`, `rs.prod ≤ 2 ^ 58`) -/

/-- Kill `w[b] = boolBin isXor (f w) (w[a₁] ^^ w[a₂] ^^ obs[p])` when `f` is `obs[q]`,
a `seedZero` of size ≤ 2, or `w[a₃] ^^ obs[p]` (same `p`). -/
lemma linTerm_bin_seed2XorObs_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {b a₁ a₂ p : Fin 64} (hb5 : 5 ≤ b.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁b : a₁ ≠ b) (ha₂b : a₂ ≠ b) (isXor : Bool) {f : u64 → Bool}
    (hf : (∃ q : Fin 64, ∀ w, f w = (obs w).getLsbD q.val) ∨
      (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
        ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
      (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) ∨
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)))
    (heq : ∀ w : u64, w.getLsbD b.val =
      boolBin isXor (f w) (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) :
    False := by
  cases isXor
  · obtain ⟨w, hall, hp0, _⟩ := hobs.highAll_one_obs_zero_zero p p
    have hw := heq w
    rw [boolBin_false, hall b hb5, hall a₁ ha₁5, hall a₂ ha₂5, hp0, Bool.xor_self,
      Bool.false_xor, Bool.and_false] at hw
    exact Bool.noConfusion hw
  · rcases hf with ⟨q, hq⟩ | ⟨S, hSc, hbS, hSh, hZ⟩ | ⟨a₃, ha₃b, ha₃⟩ | hself
    · by_cases hqp : q = p
      · subst hqp
        have hw := heq (BitVec.twoPow 64 b.val)
        simp only [boolBin_true, hq, twoPow_getLsbD,
          decide_eq_false ha₁b, decide_eq_false ha₂b, Bool.false_xor, Bool.xor_self] at hw
        exact Bool.noConfusion hw
      · obtain ⟨w, hlow, hne⟩ := hobs.highBits_zero_obs_xor {b, a₁, a₂} q p
          (by have := Finset.card_insert_le b {a₁, a₂}; have := Finset.card_le_two (a := a₁) (b := a₂); omega)
          (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hb5
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact ha₁5
            · rw [Finset.mem_singleton.mp hx]; exact ha₂5) hqp
        have hw := heq w
        rw [boolBin_true, hq w, hlow b (Finset.mem_insert_self b _),
          hlow a₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)),
          hlow a₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))),
          Bool.false_xor, Bool.false_xor] at hw
        exact hne ((by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw)
    · let T := insert b (insert a₁ (insert a₂ S))
      have hTc : T.card ≤ 5 := by
        show (insert b (insert a₁ (insert a₂ S))).card ≤ 5
        have h1 := Finset.card_insert_le b (insert a₁ (insert a₂ S))
        have h2 := Finset.card_insert_le a₁ (insert a₂ S)
        have h3 := Finset.card_insert_le a₂ S
        omega
      have hTh : ∀ x ∈ T, 5 ≤ x.val := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb5
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha₁5
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha₂5
        · exact hSh x hx
      obtain ⟨w, hlow, hp1⟩ := hobs.highBits_zero_obs_true T p hTc hTh
      have hw := heq w
      rw [boolBin_true,
        hZ w (fun x hx => hlow x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))),
        hlow b (Finset.mem_insert_self b _),
        hlow a₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)),
        hlow a₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ _))),
        hp1, Bool.false_xor, Bool.false_xor, Bool.false_xor] at hw
      exact Bool.noConfusion hw
    · have hw := heq (BitVec.twoPow 64 b.val)
      simp only [boolBin_true, ha₃, twoPow_getLsbD,
        decide_eq_false ha₁b, decide_eq_false ha₂b, decide_eq_false ha₃b, Bool.false_xor,
        Bool.xor_self] at hw
      exact Bool.noConfusion hw
    · exact not_const_highBit b false fun w => by
        simpa [boolBin_true, hself w, Bool.xor_self] using heq w

/-- `OneSlack` subcase `O_o = 4` (`O_m = 3, G_m = 3, G_c = G_o = G_g = 0`). -/
lemma oneSlack_obs4_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo4 : (outputsOf I.c .obs).card = 4) : False := by
  have hprod := h.prod_le
  have hobsSub5 := h.obs_sub
  have hcount := h.obs_add_mix
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h5card := card_lowBits (n := 5) (by decide)
  have hmixCard : (outputsOf I.c .mix).card = 3 := by omega
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hJcard : (guessInIndices I.c).card = 57 := by
    rw [card_guessInIndices I.c hinj hGguess, hM57]
  have hnotBothLow : ∀ x y : Fin 64, x ≠ y →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → 5 ≤ x.val ∨ 5 ≤ y.val :=
    fun x y hxy hxO hyO => by
      by_contra hcon; push Not at hcon
      have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_lowBits.mpr hcon.1
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_lowBits.mpr hcon.2
        · exact hobsSub5 hk
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
        Finset.card_insert_of_notMem hyO, h5card] at hcard
      omega
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r => by
    by_contra hno; push Not at hno
    have h1 := S_mix_card_add_unused_le I.c hinj {r}
      (by rw [hGmix]; exact Finset.subset_univ _)
      (fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno)
    rw [Finset.card_singleton] at h1; omega
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  obtain ⟨c, hoc⟩ := honto r₂
  have hab : a ≠ b := fun h' => by
    subst h'; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  have hac : a ≠ c := fun h' => by
    subst h'; rw [hoa] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₀, r₂] at this
  have hbc : b ≠ c := fun h' => by
    subst h'; rw [hob] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₁, r₂] at this
  have haO : a ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at this; simp at this
  have hbO : b ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this; simp at this
  have hcO : c ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)] at this; simp at this
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo),
      (fun h' => by rw [h', hoc] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hAll : ∃ g : Fin I.rs.prod, ∀ j ∈ guessInIndices I.c, digitBits I.rs g j = true := by
    obtain ⟨g, hg⟩ := I.guess_eval_surjective (fun _ => true)
    refine ⟨g, fun j hj => ?_⟩
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    simpa [hmo, Program.trace_input, inputWires_natAdd] using congrFun hg ⟨m, hmS⟩
  have hForce : ∀ α ∉ guessInIndices I.c, digitWidth I.rs ≤ 58 ∨
      ∀ w : u64, (∀ m ∈ outputsOf I.c .guess, w.getLsbD m.val = true) → I.digit w α = false := by
    intro α hα
    rcases digitBits_local_forcing I.rs 57 (guessInIndices I.c)
        (by rw [hM57] at hprod; exact hprod) hJcard hAll α hα with hD | ⟨K, hKsub, _, hF⟩
    · exact Or.inl hD
    · right
      intro w hw
      refine hF (I.guess w) fun j hj => ?_
      obtain ⟨m, hmS, _, _, _, hm⟩ := hJw j (hKsub hj)
      rw [← InvCircuit.digit, hm w, hw m hmS]
  -- Gate 0: `w[a] = boolBin isXor₀ obs[i₀] (digit α₀)`
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg1 : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr₁ (I.env w))
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hg2 : ∀ w : u64, w.getLsbD c.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hoc w).symm.trans (G₂.trace_eq (I.env w))
  by_cases ha5 : 5 ≤ a.val
  · have h_isXor₀ : isXor₀ = true := by
      cases isXor₀
      · exact (I.hobs.obs_and_ne_highBit i₀ a ha5 (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
      · rfl
    subst h_isXor₀
    have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
      obtain ⟨m, _, hma, _, _, hm⟩ := hJw α₀ hmem
      exact obs_ne_xor_seedBits I.hobs i₀ a m hma.symm fun w => by
        have hw := hg0 w; rw [boolBin_true, hm w] at hw
        rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
    have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
      have hw := hg0 w; rw [boolBin_true] at hw
      rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
    rcases hForce α₀ hα₀ with hW | hF
    · have huniq : ∀ j ∉ guessInIndices I.c, j = α₀ := fun j hj =>
        Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega)
          j (Finset.mem_compl.mpr hj) α₀ (Finset.mem_compl.mpr hα₀)
      by_cases hb5 : 5 ≤ b.val
      · cases hshape₁ with
        | gateGate =>
          exact highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
            rw [hg1 w, I.tr_gate_of_output hoa]
        | gateObs i =>
          exact I.hobs.obs_bin_seedBit_impossible hb5 ha5 isXor₁ fun w => by
            rw [hg1 w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]
        | gateGuess j =>
          have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) :=
            fun w => by rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
          by_cases hj : j ∈ guessInIndices I.c
          · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
            exact highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hm w]
          obtain rfl : j = α₀ := huniq j hj
          cases isXor₁
          · exact highBit_ne_bit_and hab (fun w => I.digit w j) hv
          · exact affine1_ne_highBit I.hobs i₀ b false hb5 fun w => by
              have hw := hv w; rw [boolBin_true, h0 w] at hw
              rw [hw, Bool.xor_false]; exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _
        | obsGuess i j =>
          cases isXor₁
          · exact I.hobs.obs_and_ne_highBit i b hb5 (fun w => I.digit w j) fun w => by
              simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm
          · by_cases hj : j ∈ guessInIndices I.c
            · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
              exact obs_ne_xor_seedBits I.hobs i b m hmb.symm fun w => by
                have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess, hm w] at hw
                rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
            obtain rfl : j = α₀ := huniq j hj
            exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha5 hb5 hab fun w => by
              have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess, h0 w] at hw
              rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ y) = (z ^^ (y ^^ (z ^^ x)))) _ _ _
      · -- `b < 5`, so `5 ≤ c.val` and ALL `m ∈ outputsOf .guess` have `5 ≤ m.val`!
        have hc5 : 5 ≤ c.val := (hnotBothLow b c hbc hbO hcO).resolve_left hb5
        have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
            LinTerm I.obs c (fun w => I.tr w u) := fun u hult => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
          · exact .obsBit p fun w => I.tr_obs w p
          · by_cases hj : j ∈ guessInIndices I.c
            · obtain ⟨m, hmS, _, hmb, hmc, hm⟩ := hJw j hj
              have hmO : m ∉ outputsOf I.c .obs := fun h' => by
                have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this
              have hm5 : 5 ≤ m.val := (hnotBothLow b m hmb.symm hbO hmO).resolve_left hb5
              exact .seedZero {m} (by simp) (by simpa using hmc.symm) (by simpa using hm5) fun w hw => by
                rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]
            · obtain rfl : j = α₀ := huniq j hj
              exact .seed1XorObs a i₀ ha5 hac fun w => by rw [I.tr_guess, h0 w]
          · have hqlt : q.val < 2 := hult q rfl
            rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
            · have hqeq : q = r₀ := Fin.ext hq0
              exact .seedZero {a} (by simp) (by simpa using hac.symm) (by simpa using ha5) fun w hw => by
                rw [hqeq, I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
            · have hqeq : q = r₁ := Fin.ext hq1
              exact .obsBit b fun w => by
                rw [hqeq, I.tr_gate_of_output hob w, I.hobs.low_lt5 w b.val (by omega)]
        exact linTerm_bin_ne_highBit I.hobs hc5 G₂.isXor
          (hLin G₂.lhs G₂.lhs_lt) (hLin G₂.rhs G₂.rhs_lt) hg2
    · -- `58 < digitWidth I.rs`, `hF` forces `digit α₀ = false` when all guess outputs are `true`!
      by_cases hi₀5 : i₀.val < 5
      · by_cases hi₀G : i₀ ∈ outputsOf I.c .guess
        · let w : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val
          have hwbit : ∀ x : Fin 64, w.getLsbD x.val = decide (x ≠ a) := fun x =>
            allOnesXorTwoPow_getLsbD a x
          have hF0 : I.digit w α₀ = false := hF w fun m hm => by
            rw [hwbit m, decide_eq_true (show m ≠ a from fun h' => by
              subst h'
              have := mem_outputsOf.mp hm
              rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at this
              simp at this)]
          have hdig := h0 w
          rw [hF0, hwbit a, decide_eq_false (not_not.mpr rfl), I.hobs.low_lt5 w i₀.val hi₀5,
            hwbit i₀, decide_eq_true (show i₀ ≠ a from fun h' => by subst h'; omega)] at hdig
          exact Bool.noConfusion hdig
        · let w : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 i₀.val
          have hwbit : ∀ x : Fin 64, w.getLsbD x.val = decide (x ≠ i₀) := fun x =>
            allOnesXorTwoPow_getLsbD i₀ x
          have hF0 : I.digit w α₀ = false := hF w fun m hm => by
            rw [hwbit m, decide_eq_true (show m ≠ i₀ from fun h' => hi₀G (h' ▸ hm))]
          have hdig := h0 w
          rw [hF0, hwbit a, decide_eq_true (show a ≠ i₀ from fun h' => by subst h'; omega),
            I.hobs.low_lt5 w i₀.val hi₀5, hwbit i₀, decide_eq_false (not_not.mpr rfl)] at hdig
          exact Bool.noConfusion hdig
      · by_cases hAllGHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val
        · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
          have hF0 := hF w fun m hm => hall m (hAllGHigh m hm)
          have hdig := h0 w; rw [hF0, hall a ha5, hi₀0] at hdig; exact Bool.noConfusion hdig
        · push Not at hAllGHigh
          obtain ⟨b₀, hb₀G, hb₀5⟩ := hAllGHigh
          have hb₀O : b₀ ∉ outputsOf I.c .obs := fun h' => by
            have := (mem_outputsOf.mp hb₀G).symm.trans (mem_outputsOf.mp h'); simp at this
          obtain ⟨w, hwb₀, hall, hi₀0⟩ :=
            I.hobs.lowBit_one_highAll_one_hiObs_false b₀ i₀ hb₀5 (by omega)
          have hF0 : I.digit w α₀ = false := hF w fun m hm => by
            by_cases hm5 : 5 ≤ m.val
            · exact hall m hm5
            · by_cases hmb₀ : m = b₀
              · exact hmb₀ ▸ hwb₀
              · exfalso
                have hmO : m ∉ outputsOf I.c .obs := fun h' => by
                  have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h'); simp at this
                rcases hnotBothLow m b₀ hmb₀ hmO hb₀O with h1 | h2 <;> omega
          have hdig := h0 w; rw [hF0, hall a ha5, hi₀0] at hdig; exact Bool.noConfusion hdig
  · -- `a < 5`: then `5 ≤ b.val`, `5 ≤ c.val`, and ALL `m ∈ outputsOf .guess` have `5 ≤ m.val`!
    have hb5 : 5 ≤ b.val := (hnotBothLow a b hab haO hbO).resolve_left ha5
    have hc5 : 5 ≤ c.val := (hnotBothLow a c hac haO hcO).resolve_left ha5
    have hAllGHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm => by
      have hmO : m ∉ outputsOf I.c .obs := fun h' => by
        have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h'); simp at this
      have hma : m ≠ a := fun h' => by
        have := (mem_outputsOf.mp hm).symm.trans (h' ▸ hoa ▸ mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀))
        simp at this
      exact (hnotBothLow a m hma.symm haO hmO).resolve_left ha5
    -- Analyze `r₁` (`w[b]`)!
    have hα₁_ex : ∃ (α₁ : Fin (digitWidth I.rs)) (p₁ : Fin 64), α₁ ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w α₁ = (w.getLsbD b.val ^^ (I.obs w).getLsbD p₁.val) := by
      cases hshape₁ with
      | gateGate =>
        exact (highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
          rw [hg1 w, I.tr_gate_of_output hoa]).elim
      | gateObs i =>
        cases isXor₁
        · exact (I.hobs.obs_and_ne_highBit i b hb5 (fun w => w.getLsbD a.val) fun w => by
            simpa [boolBin_false, I.tr_gate_of_output hoa, I.tr_obs, Bool.and_comm] using (hg1 w).symm).elim
        · exact (affine2_ne_highBit I.hobs a i b false hb5 fun w => by
            rw [hg1 w, boolBin_true, I.tr_gate_of_output hoa, I.tr_obs,
              I.hobs.low_lt5 w a.val (by omega), Bool.xor_false]).elim
      | gateGuess j =>
        have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) :=
          fun w => by rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
          exact (highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hm w]).elim
        cases isXor₁
        · exact (highBit_ne_bit_and hab (fun w => I.digit w j) hv).elim
        · exact ⟨j, a, hj, fun w => by
            have hw := hv w; rw [boolBin_true, ← I.hobs.low_lt5 w a.val (by omega)] at hw
            rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _⟩
      | obsGuess i j =>
        cases isXor₁
        · exact (I.hobs.obs_and_ne_highBit i b hb5 (fun w => I.digit w j) fun w => by
            simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
        · by_cases hj : j ∈ guessInIndices I.c
          · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
            exact (obs_ne_xor_seedBits I.hobs i b m hmb.symm fun w => by
              have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess, hm w] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _).elim
          · exact ⟨j, i, hj, fun w => by
              have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _⟩
    obtain ⟨α₁, p₁, hα₁, h1⟩ := hα₁_ex
    rcases hForce α₁ hα₁ with hW | hF
    · have huniq : ∀ j ∉ guessInIndices I.c, j = α₁ := fun j hj =>
        Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega)
          j (Finset.mem_compl.mpr hj) α₁ (Finset.mem_compl.mpr hα₁)
      have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
          LinTerm I.obs c (fun w => I.tr w u) := fun u hult => by
        rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · exact .obsBit p fun w => I.tr_obs w p
        · by_cases hj : j ∈ guessInIndices I.c
          · obtain ⟨m, hmS, _, _, hmc, hm⟩ := hJw j hj
            exact .seedZero {m} (by simp) (by simpa using hmc.symm)
              (by simpa using hAllGHigh m hmS) fun w hw => by
                rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]
          · obtain rfl : j = α₁ := huniq j hj
            exact .seed1XorObs b p₁ hb5 hbc fun w => by rw [I.tr_guess, h1 w]
        · have hqlt : q.val < 2 := hult q rfl
          rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
          · have hqeq : q = r₀ := Fin.ext hq0
            exact .obsBit a fun w => by
              rw [hqeq, I.tr_gate_of_output hoa w, I.hobs.low_lt5 w a.val (by omega)]
          · have hqeq : q = r₁ := Fin.ext hq1
            exact .seedZero {b} (by simp) (by simpa using hbc.symm) (by simpa using hb5) fun w hw => by
              rw [hqeq, I.tr_gate_of_output hob w, hw b (Finset.mem_singleton_self b)]
      exact linTerm_bin_ne_highBit I.hobs hc5 G₂.isXor
        (hLin G₂.lhs G₂.lhs_lt) (hLin G₂.rhs G₂.rhs_lt) hg2
    · by_cases hp₁5 : p₁.val < 5
      · let w : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 p₁.val
        have hwbit : ∀ x : Fin 64, w.getLsbD x.val = decide (x ≠ p₁) := fun x =>
          allOnesXorTwoPow_getLsbD p₁ x
        have hF0 : I.digit w α₁ = false := hF w fun m hm => by
          rw [hwbit m, decide_eq_true (show m ≠ p₁ from fun h' => by have := hAllGHigh m hm; subst h'; omega)]
        have hdig := h1 w
        rw [hF0, hwbit b, decide_eq_true (show b ≠ p₁ from fun h' => by subst h'; omega),
          I.hobs.low_lt5 w p₁.val hp₁5, hwbit p₁, decide_eq_false (not_not.mpr rfl)] at hdig
        exact Bool.noConfusion hdig
      · obtain ⟨w, hall, hp₁0, _⟩ := I.hobs.highAll_one_obs_zero_zero p₁ p₁
        have hF0 := hF w fun m hm => hall m (hAllGHigh m hm)
        have hdig := h1 w; rw [hF0, hall b hb5, hp₁0] at hdig; exact Bool.noConfusion hdig

/-- `OneSlack` subcase `G_g = 1` (`G_m = 2, O_m = 2, O_o = 5, G_c = G_o = 0`). -/
lemma oneSlack_guessGate_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hGg1 : (gatesOf I.c .guess).card = 1) : False := by
  have hprod := h.prod_le
  have hobsSub5 := h.obs_sub
  have hcount := h.obs_add_mix
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
  have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
  have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
  have hGc0 : (gatesOf I.c .const).card = 0 := by omega
  have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
  have hobsEq5 : outputsOf I.c .obs = lowBits 5 := Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    fun k hk => not_lt.mp (by
      rw [← mem_lowBits, ← hobsEq5]
      intro h'; rw [mem_outputsOf.mp h'] at hk; cases hk)
  obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
  have hr_g_uniq : ∀ q ∈ gatesOf I.c .guess, q = r_g := fun q hq =>
    Finset.card_le_one.mp (le_of_eq hGg1) q hq r_g hr_g
  have hneMix : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (by omega)
  let r₀ := (gatesOf I.c .mix).min' hneMix
  have hmin := (gatesOf I.c .mix).isLeast_min' hneMix
  -- Both `.mix` gates are outputs (since `O_m = G_m = 2`)!
  have hmix_onto : ∀ r ∈ gatesOf I.c .mix, ∃ x, I.c.outputs x = .gate r := fun r hr => by
    by_contra hno; push Not at hno
    have h1 := S_mix_card_add_unused_le I.c hinj {r}
      (Finset.singleton_subset_iff.mpr hr)
      (fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno)
    rw [Finset.card_singleton] at h1; omega
  obtain ⟨a, hoa⟩ := hmix_onto r₀ hmin.1
  have ha5 : 5 ≤ a.val := hge5 a (by rw [hoa, mem_gatesOf.mp hmin.1])
  obtain ⟨r₁, hr₁M, hne01⟩ := Finset.exists_mem_ne (by omega : 1 < (gatesOf I.c .mix).card) r₀
  obtain ⟨b, hob⟩ := hmix_onto r₁ hr₁M
  have hb5 : 5 ≤ b.val := hge5 b (by rw [hob, mem_gatesOf.mp hr₁M])
  have hab : a ≠ b := fun h' => hne01 (Wire.gate.inj (hoa.symm.trans (h' ▸ hob))).symm
  have hGmix_pair : gatesOf I.c .mix = {r₀, r₁} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
      (by rw [Finset.card_pair hne01.symm, hGm2])).symm
  -- Gate `r_g`: two direct guess-input children `j₁, j₂` (since `G_c = G_o = 0, G_g = 1`)
  obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
  have ⟨hglO, hgrO⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
  have hgChild : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r_g) → (wireClass I.c u).hasObs = false →
      ∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) := fun u hult huO => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at huO; cases huO
    · exact ⟨j, rfl⟩
    · cases hkg : (wireClass I.c (.gate k)).hasGuess
      · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr (WireClass.ext huO hkg))
          (Finset.notMem_empty k)
      · exact absurd (hr_g_uniq k (mem_gatesOf.mpr (WireClass.ext huO hkg)) ▸ hult k rfl) (lt_irrefl _)
  obtain ⟨j₁, hj₁⟩ := hgChild Gg.lhs Gg.lhs_lt hglO
  obtain ⟨j₂, hj₂⟩ := hgChild Gg.rhs Gg.rhs_lt hgrO
  have hrg_val : ∀ w : u64, I.tr w (.gate r_g) =
      boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) := fun w => by
    rw [InvCircuit.tr, Gg.trace_eq, hj₁, hj₂, ← InvCircuit.tr, ← InvCircuit.tr,
      I.tr_guess, I.tr_guess]
  -- Gate `r₀`: `uObs₀` must be a direct obs input `i₀`, `uGuess₀` is either `.input α₀` or `.gate r_g`
  obtain ⟨⟨isXor₀, uObs₀, uGuess₀, _, _, _, htr₀⟩, huObs₀, huGuess₀⟩ :=
    earliestMixGate_inputs I.c hmin
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 64, uObs₀ = .input (Fin.castAdd _ i₀) := by
    rcases wire_cases uObs₀ with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨p, rfl⟩
    · rw [wireClass_natAdd] at huObs₀; simp at huObs₀
    · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr huObs₀) (Finset.notMem_empty k)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, hi₀, ← InvCircuit.tr, I.tr_obs]
  have h_isXor₀ : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha5 (fun w => I.tr w uGuess₀) fun w => (hg0 w).symm).elim
    · rfl
  subst h_isXor₀
  have huG0_eq : ∀ w : u64, I.tr w uGuess₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
    fun w => by
      have hw := hg0 w; rw [boolBin_true] at hw
      rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  -- Gate `r₁` (`I.c.outputs b = .gate r₁`)
  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
  have hg1 : ∀ w : u64, w.getLsbD b.val =
      boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (G₁.trace_eq (I.env w))
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hAll_J : ∃ g : Fin I.rs.prod, ∀ j ∈ guessInIndices I.c, digitBits I.rs g j = true := by
    obtain ⟨g, hg⟩ := I.guess_eval_surjective (fun _ => true)
    refine ⟨g, fun j hj => ?_⟩
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    simpa [hmo, Program.trace_input, inputWires_natAdd] using congrFun hg ⟨m, hmS⟩
  -- Helper: classify wires `< r₁`
  have hwire1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₁) →
      (∃ p : Fin 64, u = .input (Fin.castAdd _ p)) ∨
      (∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j)) ∨
      u = .gate r₀ ∨ u = .gate r_g := fun u hult => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · cases hqc : wireClass I.c (.gate q) with
      | mk ho hg =>
        cases ho <;> cases hg
        · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
        · exact Or.inr (Or.inr (Or.inr (congrArg Wire.gate (hr_g_uniq q (mem_gatesOf.mpr hqc)))))
        · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
        · have hqM : q ∈ ({r₀, r₁} : Finset (Fin I.c.size)) := hGmix_pair ▸ mem_gatesOf.mpr hqc
          rcases Finset.mem_insert.mp hqM with rfl | hq1
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
  -- Case split on whether `r_g` is an output of `I.c`
  by_cases hrg_out : ∃ m_g ∈ outputsOf I.c .guess, I.c.outputs m_g = .gate r_g
  · -- Subcase 1a: `r_g` IS an output `m_g` (`J.card = 56`, `5 ≤ m_g.val`)
    obtain ⟨m_g, hm_gS, hmg⟩ := hrg_out
    have hmg5 : 5 ≤ m_g.val := hge5 m_g (by rw [mem_outputsOf.mp hm_gS])
    have hmga : m_g ≠ a := fun h' => by
      have := (mem_outputsOf.mp hm_gS).symm.trans (h' ▸ hoa ▸ mem_gatesOf.mp hmin.1); simp at this
    have hmgb : m_g ≠ b := fun h' => by
      have := (mem_outputsOf.mp hm_gS).symm.trans (h' ▸ hob ▸ mem_gatesOf.mp hr₁M); simp at this
    have hmg_eq : ∀ w : u64, w.getLsbD m_g.val = boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) :=
      fun w => (I.tr_gate_of_output hmg w).symm.trans (hrg_val w)
    have hJcard : (guessInIndices I.c).card = 56 := by
      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
        fun j => .input (Fin.natAdd 64 j)
      have hφ : Function.Injective φ := fun _ _ h' =>
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h')))
      have himg : (guessInIndices I.c).image φ = ((outputsOf I.c .guess).erase m_g).image I.c.outputs := by
        ext x
        simp only [guessInIndices, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
          exact ⟨k, ⟨(fun h' => by rw [h', hmg] at hkj; cases hkj), hk⟩, hkj⟩
        · rintro ⟨k, ⟨hkm, hk⟩, rfl⟩
          rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨q, hq⟩
          · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
          · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
          · have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk))
            exact absurd (hinj (hq.trans (hqeq ▸ hmg.symm))) hkm
      calc (guessInIndices I.c).card
          = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
        _ = (((outputsOf I.c .guess).erase m_g).image I.c.outputs).card := congrArg Finset.card himg
        _ = ((outputsOf I.c .guess).erase m_g).card := Finset.card_image_of_injective _ hinj
        _ = 56 := by rw [Finset.card_erase_of_mem hm_gS, hM57]
    -- `uGuess₀` cannot be `.gate r_g` (else `w[a] = obs[i₀] ^^ w[m_g]`), so `uGuess₀ = .input α₀`!
    obtain ⟨α₀, hα₀in⟩ : ∃ α₀ : Fin (digitWidth I.rs), uGuess₀ = .input (Fin.natAdd 64 α₀) := by
      rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀⟩ | ⟨q, hq⟩
      · exfalso; have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
        rw [hp, wireClass_castAdd] at hwc; simp at hwc
      · exact ⟨α₀, hα₀⟩
      · exfalso
        have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
        exact I.hobs.obs_bin_seedBit_impossible ha5 hmg5 true fun w => by
          have hw := hg0 w; rw [hq, hqeq, I.tr_gate_of_output hmg w] at hw; exact hw
    have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
      have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
    have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
      obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
      exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
        have hw := h0 w; rw [hm w] at hw
        rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = (y ^^ (x ^^ y))) _ _
    have hforbid : 58 < digitWidth I.rs → ∀ {α β : Fin (digitWidth I.rs)},
        α ∉ guessInIndices I.c → β ∉ guessInIndices I.c → α ≠ β →
        ∀ w : u64, (∀ j ∈ guessInIndices I.c, I.digit w j = true) →
          ¬ (I.digit w α = true ∧ I.digit w β = true) := fun hWgt {_ _} hα hβ hαβ w hw =>
      digitBits_forbid_pair_of_allTrue I.rs 56 (guessInIndices I.c)
        (by rw [hM57] at hprod; exact hprod) hJcard hWgt hα hβ hαβ (I.guess w) hw
    -- Analyze `r_g`: at least one of `j₁, j₂` is `∉ J`!
    have hnotBothJ : j₁ ∉ guessInIndices I.c ∨ j₂ ∉ guessInIndices I.c := by
      by_contra hcon; push Not at hcon
      obtain ⟨m₁, _, _, _, _, hm₁⟩ := hJw j₁ hcon.1
      obtain ⟨m₂, _, _, _, _, hm₂⟩ := hJw j₂ hcon.2
      have hm₁mg : m₁ ≠ m_g := fun h' => by
        obtain ⟨_, _, hmo⟩ := (Finset.mem_filter.mp hcon.1).2
        -- Wait: `m₁ ∈ J` means `I.c.outputs m₁` is `.input`, while `I.c.outputs m_g` is `.gate r_g`!
        have := (Finset.mem_filter.mp hcon.1).2
        rcases this with ⟨k, _, hko⟩
        have hm1eq : k = m₁ := by
          have hk := I.digit_of_output hko
          by_contra hne
          exact highBit_ne_boolBin_bits hne hne false fun w => by
            rw [← hk w, hm₁ w, boolBin_false, Bool.and_self]
        rw [hm1eq, h', hmg] at hko; cases hko
      have hm₂mg : m₂ ≠ m_g := fun h' => by
        rcases (Finset.mem_filter.mp hcon.2).2 with ⟨k, _, hko⟩
        have hm2eq : k = m₂ := by
          have hk := I.digit_of_output hko
          by_contra hne
          exact highBit_ne_boolBin_bits hne hne false fun w => by
            rw [← hk w, hm₂ w, boolBin_false, Bool.and_self]
        rw [hm2eq, h', hmg] at hko; cases hko
      exact highBit_ne_boolBin_bits hm₁mg hm₂mg Gg.isXor fun w => by
        rw [hmg_eq w, hm₁ w, hm₂ w]
    -- Helper: kill `w[m_g] = boolBin Gg.isXor (digit u) (digit v)` when `u ∉ J`!
    have hkill_rg : ∀ (u v : Fin (digitWidth I.rs)), u ∉ guessInIndices I.c → (u = α₀ ∨ v ≠ α₀) →
        (∀ w, w.getLsbD m_g.val = boolBin Gg.isXor (I.digit w u) (I.digit w v)) → False := by
      intro u v hu hvα huv
      by_cases hu0 : u = α₀
      · subst hu0
        by_cases hvJ : v ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw v hvJ
          cases his : Gg.isXor
          · have hmmg : m ≠ m_g := fun h' => by
              rcases (Finset.mem_filter.mp hvJ).2 with ⟨k, _, hko⟩
              have hkm : k = m := by
                by_contra hne
                exact highBit_ne_boolBin_bits hne hne false fun w => by
                  rw [← I.digit_of_output hko w, hm w, boolBin_false, Bool.and_self]
              rw [hkm, h', hmg] at hko; cases hko
            exact highBit_ne_bit_and hmmg (fun w => I.digit w u) fun w => by
              simpa [his, boolBin_false, hm w, Bool.and_comm] using huv w
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {m_g, a, m} i₀
              (by have := Finset.card_insert_le m_g {a, m}; have := Finset.card_le_two (a := a) (b := m); omega)
              (fun p hp => by
                rcases Finset.mem_insert.mp hp with rfl | hp
                · exact hmg5
                rcases Finset.mem_insert.mp hp with rfl | hp
                · exact ha5
                · rw [Finset.mem_singleton.mp hp]; exact hm5)
            have hw := huv w
            rw [his, boolBin_true, h0 w, hm w,
              hlow m_g (Finset.mem_insert_self m_g _),
              hlow a (Finset.mem_insert_of_mem (Finset.mem_insert_self a _)),
              hlow m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))),
              hi₀1] at hw
            exact Bool.noConfusion hw
        · by_cases hvu : v = u
          · subst v
            cases his : Gg.isXor
            · exact I.hobs.obs_bin_seedBit_impossible hmg5 ha5 true fun w => by
                have hw := huv w; rw [his, boolBin_false, Bool.and_self, h0 w] at hw
                rw [hw, boolBin_true, Bool.xor_comm]
            · exact not_const_highBit m_g false fun w => by
                simpa [his, boolBin_true, Bool.xor_self] using huv w
          · -- `v ∉ J, v ≠ α₀`:
            cases his : Gg.isXor
            · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {m_g, a} i₀ Finset.card_le_two
                (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                                · exact hmg5
                                · rw [Finset.mem_singleton.mp hp]; exact ha5)
              have hw := huv w
              rw [his, boolBin_false, h0 w, hhigh m_g (Finset.mem_insert_self m_g _),
                hhigh a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)),
                hi₀1, Bool.xor_self, Bool.false_and] at hw
              exact Bool.noConfusion hw
            · -- `digit v = w[m_g] ^^ w[a] ^^ obs[i₀]`!
              have hv_eq : ∀ w : u64,
                  I.digit w v = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
                fun w => by
                  have hw := huv w; rw [his, boolBin_true, h0 w] at hw
                  rw [hw]; exact (by decide : ∀ x y z : Bool, z = (((x ^^ y) ^^ z) ^^ x ^^ y)) _ _ _
              -- Kill `r₁` (`w[b] = boolBin G₁.isXor lhs rhs`) when both sides avoid fresh indices!
              have hkill_r1_known :
                  (∀ j, G₁.lhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v) →
                  (∀ j, G₁.rhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v) →
                  False := by
                intro hLok hRok
                have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                    (∀ k, w_u = .gate k → k < r₁) →
                    (∀ j, w_u = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v) →
                    (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
                    (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                    (∀ w, I.tr w w_u = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) := by
                  intro w_u hult hjok
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
                  · rcases hjok j rfl with hj | rfl | rfl
                    · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
                      exact Or.inr (Or.inl ⟨{m}, by simp, by simpa using hmb.symm,
                        by simpa using hm5, fun w hw => by
                          rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]⟩)
                    · exact Or.inr (Or.inr (Or.inl fun w => by rw [I.tr_guess, h0 w]))
                    · exact Or.inr (Or.inr (Or.inr fun w => by rw [I.tr_guess, hv_eq w]))
                  · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm,
                      by simpa using ha5, fun w hw => by
                        rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
                  · exact Or.inr (Or.inl ⟨{m_g}, by simp, by simpa using hmgb.symm,
                      by simpa using hmg5, fun w hw => by
                        rw [I.tr_gate_of_output hmg w, hw m_g (Finset.mem_singleton_self m_g)]⟩)
                -- Wires below `r₁` are either `LinTerm`s or the seed-2 form `w[m_g] ^^ w[a] ^^ obs[i₀]`.
                have hlin : ∀ {f : u64 → Bool}, ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
                    (∀ w, f w = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val))) → LinTerm I.obs b f := by
                  rintro f (⟨q, hq⟩ | ⟨S, hSc, hbS, hSh, hZ⟩ | h3)
                  · exact .obsBit q hq
                  · exact .seedZero S hSc hbS hSh hZ
                  · exact .seed1XorObs a i₀ ha5 hab h3
                have hL := hclass G₁.lhs G₁.lhs_lt hLok
                have hR := hclass G₁.rhs G₁.rhs_lt hRok
                have hcompat : ∀ {f : u64 → Bool}, ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
                    (∀ w, f w = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                    (∀ w, f w = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val))) →
                    ((∃ q : Fin 64, ∀ w, f w = (I.obs w).getLsbD q.val) ∨
                    (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                      ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
                    (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                    (∀ w, f w = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val))) := by
                  rintro f (h1 | h2 | h3 | h4)
                  exacts [Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inl ⟨a, hab, h3⟩)),
                    Or.inr (Or.inr (Or.inr h4))]
                by_cases hR4 : ∀ w, I.tr w G₁.rhs =
                    (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)
                · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 hmg5 ha5 hmgb hab G₁.isXor
                    (hcompat hL) fun w => by rw [hg1 w, hR4 w]
                by_cases hL4 : ∀ w, I.tr w G₁.lhs =
                    (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)
                · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 hmg5 ha5 hmgb hab G₁.isXor
                    (hcompat hR) fun w => by rw [hg1 w, boolBin_comm, hL4 w]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hlin (hL.imp_right (·.imp_right (·.resolve_right hL4))))
                  (hlin (hR.imp_right (·.imp_right (·.resolve_right hR4)))) hg1
              by_cases hW : digitWidth I.rs ≤ 58
              · have hcompl : ∀ j : Fin (digitWidth I.rs), j ∈ guessInIndices I.c ∨ j = u ∨ j = v := by
                  intro j
                  by_cases hj : j ∈ guessInIndices I.c
                  · exact Or.inl hj
                  right
                  have hsub : ({u, v} : Finset (Fin (digitWidth I.rs))) ⊆ (guessInIndices I.c)ᶜ := by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx
                    · exact Finset.mem_compl.mpr hu
                    · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_compl.mpr hvJ
                  have heq : ({u, v} : Finset (Fin (digitWidth I.rs))) = (guessInIndices I.c)ᶜ :=
                    Finset.eq_of_subset_of_card_le hsub (by
                      rw [Finset.card_pair (Ne.symm hvu), Finset.card_compl, Fintype.card_fin, hJcard]; omega)
                  have hjmem : j ∈ ({u, v} : Finset (Fin (digitWidth I.rs))) :=
                    heq ▸ Finset.mem_compl.mpr hj
                  rcases Finset.mem_insert.mp hjmem with rfl | hj1
                  · exact Or.inl rfl
                  · exact Or.inr (Finset.mem_singleton.mp hj1)
                exact hkill_r1_known (fun j _ => hcompl j) (fun j _ => hcompl j)
              · -- `58 < digitWidth I.rs`: if `r₁` uses a fresh `γ ∉ J ∪ {u, v}`, kill it via `hforbid`!
                have hWgt : 58 < digitWidth I.rs := by omega
                have hgamma_zero : ∀ (w : u64) (γ : Fin (digitWidth I.rs)),
                    (∀ j ∈ guessInIndices I.c, I.digit w j = true) → w.getLsbD m_g.val = true →
                    γ ∉ guessInIndices I.c → γ ≠ u → γ ≠ v → I.digit w γ = false := by
                  intro w γ hwJ hwmg hγ hγu hγv
                  cases hd : I.digit w γ
                  · rfl
                  · exfalso
                    have hu0 : I.digit w u = false := by
                      cases hdu : I.digit w u
                      · rfl
                      · exact (hforbid hWgt hu hγ hγu.symm w hwJ ⟨hdu, hd⟩).elim
                    have hv0 : I.digit w v = false := by
                      cases hdv : I.digit w v
                      · rfl
                      · exact (hforbid hWgt hvJ hγ hγv.symm w hwJ ⟨hdv, hd⟩).elim
                    have hmg' := huv w
                    rw [his, boolBin_true, hu0, hv0, hwmg] at hmg'
                    exact Bool.noConfusion hmg'
                have hallOnes_J : ∀ j ∈ guessInIndices I.c, I.digit (BitVec.allOnes 64) j = true := fun j hj => by
                  obtain ⟨m, _, _, _, _, hm⟩ := hJw j hj
                  rw [hm, BitVec.getLsbD_allOnes, decide_eq_true m.isLt]
                let w_b : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 b.val
                have hw_b_bit : ∀ x : Fin 64, w_b.getLsbD x.val = decide (x ≠ b) := fun x =>
                  allOnesXorTwoPow_getLsbD b x
                have hw_b_J : ∀ j ∈ guessInIndices I.c, I.digit w_b j = true := fun j hj => by
                  obtain ⟨m, _, _, _, hmb, hm⟩ := hJw j hj
                  rw [hm, hw_b_bit m, decide_eq_true hmb]
                have hkill_fresh : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size) (γ : Fin (digitWidth I.rs)),
                    (∀ k, w_u = .gate k → k < r₁) → γ ∉ guessInIndices I.c → γ ≠ u → γ ≠ v →
                    (∀ w, w.getLsbD b.val = boolBin G₁.isXor (I.tr w w_u) (I.digit w γ)) → False := by
                  intro w_u γ hult hγ hγu hγv heq
                  cases his1 : G₁.isXor
                  · have hw := heq (BitVec.allOnes 64)
                    rw [his1, boolBin_false, hgamma_zero (BitVec.allOnes 64) γ hallOnes_J
                      (by rw [BitVec.getLsbD_allOnes, decide_eq_true m_g.isLt]) hγ hγu hγv,
                      Bool.and_false, BitVec.getLsbD_allOnes, decide_eq_true b.isLt] at hw
                    exact Bool.noConfusion hw
                  · rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                    · obtain ⟨w, hall, hi₀0, hp0⟩ := I.hobs.highAll_one_obs_zero_zero i₀ p
                      refine hforbid hWgt hu hγ hγu.symm w (fun j' hj' => ?_) ⟨?_, ?_⟩
                      · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j' hj'
                        rw [hm w, hall m hm5]
                      · rw [h0 w, hall a ha5, hi₀0]; rfl
                      · have hw := heq w
                        rw [his1, boolBin_true, I.tr_obs, hall b hb5, hp0, Bool.false_xor] at hw
                        exact hw.symm
                    · by_cases hj : j ∈ guessInIndices I.c
                      · have hw := heq w_b
                        rw [his1, boolBin_true, I.tr_guess, hw_b_J j hj,
                          hgamma_zero w_b γ hw_b_J (by rw [hw_b_bit m_g, decide_eq_true hmgb]) hγ hγu hγv,
                          Bool.xor_false, hw_b_bit b, decide_eq_false (not_not.mpr rfl)] at hw
                        exact Bool.noConfusion hw
                      · by_cases hju : j = u
                        · subst hju
                          obtain ⟨w, hall, hi₀1⟩ := I.hobs.highAll_one_obs_true i₀
                          have hwJ : ∀ j' ∈ guessInIndices I.c, I.digit w j' = true := fun j' hj' => by
                            obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j' hj'; rw [hm w, hall m hm5]
                          have hw := heq w
                          rw [his1, boolBin_true, I.tr_guess, h0 w, hall a ha5, hi₀1, Bool.xor_self,
                            hgamma_zero w γ hwJ (hall m_g hmg5) hγ hγu hγv, Bool.xor_false,
                            hall b hb5] at hw
                          exact Bool.noConfusion hw
                        · by_cases hjv : j = v
                          · subst hjv
                            obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                            have hwJ : ∀ j' ∈ guessInIndices I.c, I.digit w j' = true := fun j' hj' => by
                              obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j' hj'; rw [hm w, hall m hm5]
                            have hw := heq w
                            rw [his1, boolBin_true, I.tr_guess, hv_eq w, hall m_g hmg5, hall a ha5, hi₀0,
                              Bool.xor_self, Bool.false_xor,
                              hgamma_zero w γ hwJ (hall m_g hmg5) hγ hγu hγv, Bool.xor_false,
                              hall b hb5] at hw
                            exact Bool.noConfusion hw
                          · have hw := heq (BitVec.allOnes 64)
                            rw [his1, boolBin_true, I.tr_guess,
                              hgamma_zero (BitVec.allOnes 64) j hallOnes_J
                                (by rw [BitVec.getLsbD_allOnes, decide_eq_true m_g.isLt]) hj hju hjv,
                              hgamma_zero (BitVec.allOnes 64) γ hallOnes_J
                                (by rw [BitVec.getLsbD_allOnes, decide_eq_true m_g.isLt]) hγ hγu hγv,
                              Bool.xor_false, BitVec.getLsbD_allOnes, decide_eq_true b.isLt] at hw
                            exact Bool.noConfusion hw
                    · have hw := heq w_b
                      rw [his1, boolBin_true, I.tr_gate_of_output hoa w_b, hw_b_bit a, decide_eq_true hab,
                        hgamma_zero w_b γ hw_b_J (by rw [hw_b_bit m_g, decide_eq_true hmgb]) hγ hγu hγv,
                        Bool.xor_false, hw_b_bit b, decide_eq_false (not_not.mpr rfl)] at hw
                      exact Bool.noConfusion hw
                    · have hw := heq w_b
                      rw [his1, boolBin_true, I.tr_gate_of_output hmg w_b, hw_b_bit m_g, decide_eq_true hmgb,
                        hgamma_zero w_b γ hw_b_J (by rw [hw_b_bit m_g, decide_eq_true hmgb]) hγ hγu hγv,
                        Bool.xor_false, hw_b_bit b, decide_eq_false (not_not.mpr rfl)] at hw
                      exact Bool.noConfusion hw
                by_cases hL : ∀ j, G₁.lhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v
                · by_cases hR : ∀ j, G₁.rhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = u ∨ j = v
                  · exact hkill_r1_known hL hR
                  · push Not at hR
                    obtain ⟨γ, hRγ, hγ, hγu, hγv⟩ := hR
                    exact hkill_fresh G₁.lhs γ G₁.lhs_lt hγ hγu hγv fun w => by
                      simpa [hRγ, I.tr_guess] using hg1 w
                · push Not at hL
                  obtain ⟨γ, hLγ, hγ, hγu, hγv⟩ := hL
                  exact hkill_fresh G₁.rhs γ G₁.rhs_lt hγ hγu hγv fun w => by
                    simpa [hLγ, I.tr_guess, boolBin_comm] using hg1 w
      · -- `u ∉ J, u ≠ α₀`:
        by_cases hvJ : v ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, hma, hmb, hm⟩ := hJw v hvJ
          have hmmg : m ≠ m_g := fun h' => by
            rcases (Finset.mem_filter.mp hvJ).2 with ⟨k, _, hko⟩
            have hkm : k = m := by
              by_contra hne
              exact highBit_ne_boolBin_bits hne hne false fun w => by
                rw [← I.digit_of_output hko w, hm w, boolBin_false, Bool.and_self]
            rw [hkm, h', hmg] at hko; cases hko
          cases his : Gg.isXor
          · exact highBit_ne_bit_and hmmg (fun w => I.digit w u) fun w => by
              simpa [his, boolBin_false, hm w, Bool.and_comm] using huv w
          · -- `digit u = w[m_g] ^^ w[m]`!
            have hu_eq : ∀ w : u64, I.digit w u = (w.getLsbD m_g.val ^^ w.getLsbD m.val) := fun w => by
              have hw := huv w; rw [his, boolBin_true, hm w] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
            have hLin_known : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                (∀ k, w_u = .gate k → k < r₁) →
                (∀ j, w_u = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u) →
                LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hjok => by
              rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
              · exact .obsBit p fun w => I.tr_obs w p
              · rcases hjok j rfl with hj | rfl | rfl
                · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                  exact .seedZero {m'} (by simp) (by simpa using hm'b.symm)
                    (by simpa using hm'5) fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                · exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
                · exact .seedZero {m_g, m} Finset.card_le_two (by simp [hmgb.symm, hmb.symm])
                    (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                                    · exact hmg5
                                    · rw [Finset.mem_singleton.mp hx]; exact hm5) fun w hw => by
                    rw [I.tr_guess, hu_eq w, hw m_g (Finset.mem_insert_self m_g _),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), Bool.xor_false]
              · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                  rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
              · exact .seedZero {m_g} (by simp) (by simpa using hmgb.symm) (by simpa using hmg5) fun w hw => by
                  rw [I.tr_gate_of_output hmg w, hw m_g (Finset.mem_singleton_self m_g)]
            by_cases hW : digitWidth I.rs ≤ 58
            · have hcompl : ∀ j : Fin (digitWidth I.rs), j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u := by
                intro j
                by_cases hj : j ∈ guessInIndices I.c
                · exact Or.inl hj
                right
                have hsub : ({α₀, u} : Finset (Fin (digitWidth I.rs))) ⊆ (guessInIndices I.c)ᶜ := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact Finset.mem_compl.mpr hα₀
                  · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_compl.mpr hu
                have heq : ({α₀, u} : Finset (Fin (digitWidth I.rs))) = (guessInIndices I.c)ᶜ :=
                  Finset.eq_of_subset_of_card_le hsub (by
                    rw [Finset.card_pair (Ne.symm hu0), Finset.card_compl, Fintype.card_fin, hJcard]; omega)
                have hjmem : j ∈ ({α₀, u} : Finset (Fin (digitWidth I.rs))) :=
                  heq ▸ Finset.mem_compl.mpr hj
                rcases Finset.mem_insert.mp hjmem with rfl | hj1
                · exact Or.inl rfl
                · exact Or.inr (Finset.mem_singleton.mp hj1)
              exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                (hLin_known G₁.lhs G₁.lhs_lt fun j _ => hcompl j)
                (hLin_known G₁.rhs G₁.rhs_lt fun j _ => hcompl j) hg1
            · have hWgt : 58 < digitWidth I.rs := by omega
              let w_m : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 m_g.val
              have hw_m_bit : ∀ x : Fin 64, w_m.getLsbD x.val = decide (x ≠ m_g) := fun x =>
                allOnesXorTwoPow_getLsbD m_g x
              have hw_m_J : ∀ j ∈ guessInIndices I.c, I.digit w_m j = true := fun j hj => by
                obtain ⟨m', _, _, _, _, hm'⟩ := hJw j hj
                have hm'mg : m' ≠ m_g := fun h' => by
                  rcases (Finset.mem_filter.mp hj).2 with ⟨k, _, hko⟩
                  have hkm : k = m' := by
                    by_contra hne
                    exact highBit_ne_boolBin_bits hne hne false fun w => by
                      rw [← I.digit_of_output hko w, hm' w, boolBin_false, Bool.and_self]
                  rw [hkm, h', hmg] at hko; cases hko
                rw [hm', hw_m_bit m', decide_eq_true hm'mg]
              have hw_m_u : I.digit w_m u = true := by
                rw [hu_eq, hw_m_bit m_g, hw_m_bit m, decide_eq_false (not_not.mpr rfl),
                  decide_eq_true hmmg]; rfl
              have hw_m_zero : ∀ γ : Fin (digitWidth I.rs), γ ∉ guessInIndices I.c → γ ≠ u →
                  I.digit w_m γ = false := fun γ hγ hγu => by
                cases hd : I.digit w_m γ
                · rfl
                · exact (hforbid hWgt hu hγ hγu.symm w_m hw_m_J ⟨hw_m_u, hd⟩).elim
              let w_mb : u64 := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 m_g.val ^^^ BitVec.twoPow 64 b.val
              have hw_mb_bit : ∀ x : Fin 64, w_mb.getLsbD x.val = decide (x ≠ m_g ∧ x ≠ b) := fun x => by
                simp only [w_mb, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, x.isLt, decide_true,
                  twoPow_getLsbD, Bool.true_xor]
                by_cases hxm : x = m_g
                · subst hxm; simp [hmgb]
                · by_cases hxb : x = b
                  · subst hxb; simp [hxm]
                  · simp [hxm, hxb]
              have hw_mb_J : ∀ j ∈ guessInIndices I.c, I.digit w_mb j = true := fun j hj => by
                obtain ⟨m', _, _, _, hm'b, hm'⟩ := hJw j hj
                have hm'mg : m' ≠ m_g := fun h' => by
                  rcases (Finset.mem_filter.mp hj).2 with ⟨k, _, hko⟩
                  have hkm : k = m' := by
                    by_contra hne
                    exact highBit_ne_boolBin_bits hne hne false fun w => by
                      rw [← I.digit_of_output hko w, hm' w, boolBin_false, Bool.and_self]
                  rw [hkm, h', hmg] at hko; cases hko
                rw [hm', hw_mb_bit m', decide_eq_true ⟨hm'mg, hm'b⟩]
              have hw_mb_u : I.digit w_mb u = true := by
                rw [hu_eq, hw_mb_bit m_g, hw_mb_bit m, decide_eq_false (fun h' => h'.1 rfl),
                  decide_eq_true ⟨hmmg, hmb⟩]; rfl
              have hw_mb_zero : ∀ γ : Fin (digitWidth I.rs), γ ∉ guessInIndices I.c → γ ≠ u →
                  I.digit w_mb γ = false := fun γ hγ hγu => by
                cases hd : I.digit w_mb γ
                · rfl
                · exact (hforbid hWgt hu hγ hγu.symm w_mb hw_mb_J ⟨hw_mb_u, hd⟩).elim
              have hkill_fresh : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size) (γ : Fin (digitWidth I.rs)),
                  (∀ k, w_u = .gate k → k < r₁) → γ ∉ guessInIndices I.c → γ ≠ α₀ → γ ≠ u →
                  (∀ w, w.getLsbD b.val = boolBin G₁.isXor (I.tr w w_u) (I.digit w γ)) → False := by
                intro w_u γ hult hγ hγα₀ hγu heq
                cases his1 : G₁.isXor
                · have hw := heq w_m
                  rw [his1, boolBin_false, hw_m_zero γ hγ hγu, Bool.and_false,
                    hw_m_bit b, decide_eq_true hmgb.symm] at hw
                  exact Bool.noConfusion hw
                · rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · obtain ⟨w, hall, hi₀0, hp0⟩ := I.hobs.highAll_one_obs_zero_zero i₀ p
                    refine hforbid hWgt hα₀ hγ hγα₀.symm w (fun j' hj' => ?_) ⟨?_, ?_⟩
                    · obtain ⟨m', _, hm'5, _, _, hm'⟩ := hJw j' hj'; rw [hm' w, hall m' hm'5]
                    · rw [h0 w, hall a ha5, hi₀0]; rfl
                    · have hw := heq w
                      rw [his1, boolBin_true, I.tr_obs, hall b hb5, hp0, Bool.false_xor] at hw
                      exact hw.symm
                  · by_cases hj : j ∈ guessInIndices I.c
                    · have hw := heq w_mb
                      rw [his1, boolBin_true, I.tr_guess, hw_mb_J j hj, hw_mb_zero γ hγ hγu,
                        Bool.xor_false, hw_mb_bit b, decide_eq_false (fun h' => h'.2 rfl)] at hw
                      exact Bool.noConfusion hw
                    · by_cases hju : j = u
                      · subst hju
                        have hw := heq w_mb
                        rw [his1, boolBin_true, I.tr_guess, hw_mb_u, hw_mb_zero γ hγ hγu,
                          Bool.xor_false, hw_mb_bit b, decide_eq_false (fun h' => h'.2 rfl)] at hw
                        exact Bool.noConfusion hw
                      · have hw := heq w_m
                        rw [his1, boolBin_true, I.tr_guess, hw_m_zero j hj hju, hw_m_zero γ hγ hγu,
                          Bool.xor_false, hw_m_bit b, decide_eq_true hmgb.symm] at hw
                        exact Bool.noConfusion hw
                  · have hw := heq w_mb
                    rw [his1, boolBin_true, I.tr_gate_of_output hoa w_mb, hw_mb_bit a,
                      decide_eq_true ⟨hmga.symm, hab⟩, hw_mb_zero γ hγ hγu, Bool.xor_false,
                      hw_mb_bit b, decide_eq_false (fun h' => h'.2 rfl)] at hw
                    exact Bool.noConfusion hw
                  · have hw := heq w_m
                    rw [his1, boolBin_true, I.tr_gate_of_output hmg w_m, hw_m_bit m_g,
                      decide_eq_false (not_not.mpr rfl), hw_m_zero γ hγ hγu, Bool.xor_false,
                      hw_m_bit b, decide_eq_true hmgb.symm] at hw
                    exact Bool.noConfusion hw
              by_cases hL : ∀ j, G₁.lhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u
              · by_cases hR : ∀ j, G₁.rhs = .input (Fin.natAdd 64 j) → j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = u
                · exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                    (hLin_known G₁.lhs G₁.lhs_lt hL) (hLin_known G₁.rhs G₁.rhs_lt hR) hg1
                · push Not at hR
                  obtain ⟨γ, hRγ, hγ, hγα₀, hγu⟩ := hR
                  exact hkill_fresh G₁.lhs γ G₁.lhs_lt hγ hγα₀ hγu fun w => by
                    simpa [hRγ, I.tr_guess] using hg1 w
              · push Not at hL
                obtain ⟨γ, hLγ, hγ, hγα₀, hγu⟩ := hL
                exact hkill_fresh G₁.rhs γ G₁.rhs_lt hγ hγα₀ hγu fun w => by
                  simpa [hLγ, I.tr_guess, boolBin_comm] using hg1 w
        · -- `u ∉ J, u ≠ α₀, v ∉ J`:
          by_cases hvu : v = u
          · subst v
            cases his : Gg.isXor
            · -- `w[m_g] = digit u`, so `J' = insert u J` has size 57!
              have hmg_u : ∀ w : u64, I.digit w u = w.getLsbD m_g.val := fun w => by
                have hw := huv w; rw [his, boolBin_false, Bool.and_self] at hw; exact hw.symm
              let J' : Finset (Fin (digitWidth I.rs)) := insert u (guessInIndices I.c)
              have hJ'card : J'.card = 57 := by rw [Finset.card_insert_of_notMem hu, hJcard]
              have hAll_J' : ∃ g : Fin I.rs.prod, ∀ j ∈ J', digitBits I.rs g j = true := by
                obtain ⟨w, hall, _, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                refine ⟨I.guess w, fun j hj => ?_⟩
                rcases Finset.mem_insert.mp hj with rfl | hj
                · rw [← InvCircuit.digit, hmg_u w, hall m_g hmg5]
                · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj
                  rw [← InvCircuit.digit, hm w, hall m hm5]
              have hα₀J' : α₀ ∉ J' := by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hu0, hα₀⟩
              rcases digitBits_local_forcing I.rs 57 J' (by rw [hM57] at hprod; exact hprod)
                  hJ'card hAll_J' α₀ hα₀J' with hW | ⟨K, hKsub, _, hF⟩
              · have huniq : ∀ j ∉ J', j = α₀ := fun j hj =>
                  Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hJ'card]; omega)
                    j (Finset.mem_compl.mpr hj) α₀ (Finset.mem_compl.mpr hα₀J')
                have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, w_u = .gate k → k < r₁) → LinTerm I.obs b (fun w => I.tr w w_u) := by
                  intro w_u hult
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact .obsBit p fun w => I.tr_obs w p
                  · by_cases hj : j ∈ J'
                    · rcases Finset.mem_insert.mp hj with rfl | hj
                      · exact .seedZero {m_g} (by simp) (by simpa using hmgb.symm)
                          (by simpa using hmg5) fun w hw => by
                            rw [I.tr_guess, hmg_u w, hw m_g (Finset.mem_singleton_self m_g)]
                      · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
                        exact .seedZero {m} (by simp) (by simpa using hmb.symm)
                          (by simpa using hm5) fun w hw => by
                            rw [I.tr_guess, hm w, hw m (Finset.mem_singleton_self m)]
                    · obtain rfl : j = α₀ := huniq j hj
                      exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
                  · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                      rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                  · exact .seedZero {m_g} (by simp) (by simpa using hmgb.symm) (by simpa using hmg5) fun w hw => by
                      rw [I.tr_gate_of_output hmg w, hw m_g (Finset.mem_singleton_self m_g)]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hLin G₁.lhs G₁.lhs_lt) (hLin G₁.rhs G₁.rhs_lt) hg1
              · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                have hF0 : I.digit w α₀ = false := hF (I.guess w) fun j hj => by
                  rcases Finset.mem_insert.mp (hKsub hj) with rfl | hj
                  · rw [← InvCircuit.digit, hmg_u w, hall m_g hmg5]
                  · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj; rw [← InvCircuit.digit, hm w, hall m hm5]
                have hdig := h0 w; rw [hF0, hall a ha5, hi₀0] at hdig; exact Bool.noConfusion hdig
            · exact not_const_highBit m_g false fun w => by
                simpa [his, boolBin_true, Bool.xor_self] using huv w
          · by_cases hv0 : v = α₀
            · exact hvα.resolve_left hu0 hv0
            · -- `α₀, u, v` are 3 distinct non-`J` indices, so `58 < digitWidth I.rs`!
              have hWgt : 58 < digitWidth I.rs := by
                have hsub : ({α₀, u, v} : Finset (Fin (digitWidth I.rs))) ⊆ (guessInIndices I.c)ᶜ := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact Finset.mem_compl.mpr hα₀
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact Finset.mem_compl.mpr hu
                  · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_compl.mpr hvJ
                have hle := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu0, Ne.symm hv0]),
                  Finset.card_pair (Ne.symm hvu), Finset.card_compl, Fintype.card_fin, hJcard] at hle
                omega
              cases his : Gg.isXor
              · -- `w[m_g] = digit u && digit v`; at an all-high-ones seed both digits are `true`.
                obtain ⟨w, hall, _, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                have hwJ : ∀ j ∈ guessInIndices I.c, I.digit w j = true := fun j hj => by
                  obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj; rw [hm w, hall m hm5]
                have hw := huv w
                rw [his, boolBin_false, hall m_g hmg5] at hw
                exact hforbid hWgt hu hvJ (Ne.symm hvu) w hwJ (Bool.and_eq_true_iff.mp hw.symm)
              · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
                have hwJ : ∀ j ∈ guessInIndices I.c, I.digit w j = true := fun j hj => by
                  obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j hj; rw [hm w, hall m hm5]
                have hα₀1 : I.digit w α₀ = true := by rw [h0 w, hall a ha5, hi₀0]; rfl
                have hu0' : I.digit w u = false := by
                  cases hdu : I.digit w u
                  · rfl
                  · exact (hforbid hWgt hα₀ hu (Ne.symm hu0) w hwJ ⟨hα₀1, hdu⟩).elim
                have hv0' : I.digit w v = false := by
                  cases hdv : I.digit w v
                  · rfl
                  · exact (hforbid hWgt hα₀ hvJ (Ne.symm hv0) w hwJ ⟨hα₀1, hdv⟩).elim
                have hw := huv w
                rw [his, boolBin_true, hu0', hv0', hall m_g hmg5] at hw
                exact Bool.noConfusion hw
    by_cases hj₁0 : j₁ = α₀
    · exact hkill_rg j₁ j₂ (hj₁0 ▸ hα₀) (Or.inl hj₁0) hmg_eq
    · by_cases hj₂0 : j₂ = α₀
      · exact hkill_rg j₂ j₁ (hj₂0 ▸ hα₀) (Or.inl hj₂0) fun w => by rw [hmg_eq w, boolBin_comm]
      · rcases hnotBothJ with hj₁' | hj₂'
        · exact hkill_rg j₁ j₂ hj₁' (Or.inr hj₂0) hmg_eq
        · exact hkill_rg j₂ j₁ hj₂' (Or.inr hj₁0) fun w => by rw [hmg_eq w, boolBin_comm]
  · -- Subcase 1b: `r_g` is NOT an output, so `J.card = 57`!
    push Not at hrg_out
    have hJcard : (guessInIndices I.c).card = 57 := by
      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
        fun j => .input (Fin.natAdd 64 j)
      have hφ : Function.Injective φ := fun _ _ h' =>
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h')))
      have himg : (guessInIndices I.c).image φ = (outputsOf I.c .guess).image I.c.outputs := by
        ext x
        simp only [guessInIndices, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩; exact ⟨k, hk, hkj⟩
        · rintro ⟨k, hk, rfl⟩
          rcases wire_cases (I.c.outputs k) with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨q, hq⟩
          · have := mem_outputsOf.mp hk; rw [hp, wireClass_castAdd] at this; simp at this
          · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
          · have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ mem_outputsOf.mp hk))
            exact absurd (hqeq ▸ hq) (hrg_out k hk)
      calc (guessInIndices I.c).card
          = ((guessInIndices I.c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
        _ = ((outputsOf I.c .guess).image I.c.outputs).card := congrArg Finset.card himg
        _ = (outputsOf I.c .guess).card := Finset.card_image_of_injective _ hinj
        _ = 57 := hM57
    have hForce : ∀ α ∉ guessInIndices I.c, digitWidth I.rs ≤ 58 ∨
        ∀ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → I.digit w α = false := by
      intro α hα
      rcases digitBits_local_forcing I.rs 57 (guessInIndices I.c)
          (by rw [hM57] at hprod; exact hprod) hJcard hAll_J α hα with hD | ⟨K, hKsub, _, hF⟩
      · exact Or.inl hD
      · right
        intro w hw
        refine hF (I.guess w) fun j hj => ?_
        obtain ⟨m, _, hm5, _, _, hm⟩ := hJw j (hKsub hj)
        rw [← InvCircuit.digit, hm w, hw m hm5]
    by_cases hW : digitWidth I.rs ≤ 58
    · -- Unique non-`J` index `α₀` (if any exists; if none, every guess input is in `J`)
      -- Wait: `r₀` gives `I.tr w uGuess₀ = w[a] ^^ obs[i₀]`, so `uGuess₀` cannot only depend on `J`!
      have hkill_r1_of_a_m : ∀ (α₀ : Fin (digitWidth I.rs)) (hα₀ : α₀ ∉ guessInIndices I.c),
          (∀ j ∉ guessInIndices I.c, j = α₀) →
          (∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) → False := by
        intro α₀ hα₀ huniq h0
        -- Check `r_g = boolBin Gg.isXor (digit j₁) (digit j₂)`:
        -- Either `tr r_g` is a `LinTerm`, OR `tr r_g = w[a] ^^ w[m] ^^ obs[i₀]`!
        have hrg_cases : LinTerm I.obs b (fun w => I.tr w (.gate r_g)) ∨
            ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
              ∀ w, I.tr w (.gate r_g) = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (I.obs w).getLsbD i₀.val) := by
          by_cases h1 : j₁ ∈ guessInIndices I.c <;> by_cases h2 : j₂ ∈ guessInIndices I.c
          · obtain ⟨m₁, _, hm₁5, _, hm₁b, hm₁⟩ := hJw j₁ h1
            obtain ⟨m₂, _, hm₂5, _, hm₂b, hm₂⟩ := hJw j₂ h2
            left
            exact .seedZero {m₁, m₂} Finset.card_le_two (by simp [hm₁b.symm, hm₂b.symm])
              (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx
                              · exact hm₁5
                              · rw [Finset.mem_singleton.mp hx]; exact hm₂5) fun w hw => by
              rw [hrg_val w, hm₁ w, hm₂ w, hw m₁ (Finset.mem_insert_self m₁ _),
                hw m₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))]
              cases Gg.isXor <;> rfl
          · obtain ⟨m₁, _, hm₁5, _, hm₁b, hm₁⟩ := hJw j₁ h1
            obtain rfl : j₂ = α₀ := huniq j₂ h2
            cases his : Gg.isXor
            · left
              exact .seedZero {m₁} (by simp) (by simpa using hm₁b.symm) (by simpa using hm₁5) fun w hw => by
                rw [hrg_val w, his, boolBin_false, hm₁ w, hw m₁ (Finset.mem_singleton_self m₁), Bool.false_and]
            · right
              exact ⟨m₁, hm₁5, hm₁b, fun w => by
                rw [hrg_val w, his, boolBin_true, hm₁ w, h0 w]
                exact (by decide : ∀ x y z : Bool, (x ^^ (y ^^ z)) = (y ^^ x ^^ z)) _ _ _⟩
          · obtain ⟨m₂, _, hm₂5, _, hm₂b, hm₂⟩ := hJw j₂ h2
            obtain rfl : j₁ = α₀ := huniq j₁ h1
            cases his : Gg.isXor
            · left
              exact .seedZero {m₂} (by simp) (by simpa using hm₂b.symm) (by simpa using hm₂5) fun w hw => by
                rw [hrg_val w, his, boolBin_false, hm₂ w, hw m₂ (Finset.mem_singleton_self m₂), Bool.and_false]
            · right
              exact ⟨m₂, hm₂5, hm₂b, fun w => by
                rw [hrg_val w, his, boolBin_true, hm₂ w, h0 w]
                exact (by decide : ∀ x y z : Bool, ((y ^^ z) ^^ x) = (y ^^ x ^^ z)) _ _ _⟩
          · have e₁ := huniq j₁ h1
            have e₂ := huniq j₂ h2
            subst e₁ e₂
            left
            cases his : Gg.isXor
            · exact .seed1XorObs a i₀ ha5 hab fun w => by
                rw [hrg_val w, his, boolBin_false, Bool.and_self, h0 w]
            · exact .const false fun w => by rw [hrg_val w, his, boolBin_true, Bool.xor_self]
        rcases hrg_cases with hrgLin | ⟨m, hm5, hmb, hrg2⟩
        · have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
              (∀ k, w_u = .gate k → k < r₁) → LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult => by
            rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
            · exact .obsBit p fun w => I.tr_obs w p
            · by_cases hj : j ∈ guessInIndices I.c
              · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                  rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
              · obtain rfl : j = α₀ := huniq j hj
                exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
            · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
            · exact hrgLin
          exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
            (hLin G₁.lhs G₁.lhs_lt) (hLin G₁.rhs G₁.rhs_lt) hg1
        · have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
              (∀ k, w_u = .gate k → k < r₁) →
              (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
              (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
              (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, I.tr w w_u = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
              (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (I.obs w).getLsbD i₀.val)) := by
            intro w_u hult
            rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
            · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
            · by_cases hj : j ∈ guessInIndices I.c
              · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                exact Or.inr (Or.inl ⟨{m'}, by simp, by simpa using hm'b.symm,
                  by simpa using hm'5, fun w hw => by
                    rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]⟩)
              · obtain rfl : j = α₀ := huniq j hj
                exact Or.inr (Or.inr (Or.inl ⟨a, hab, fun w => by rw [I.tr_guess, h0 w]⟩))
            · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm, by simpa using ha5, fun w hw => by
                rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
            · exact Or.inr (Or.inr (Or.inr hrg2))
          by_cases hLg : G₁.lhs = .gate r_g
          · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm5 hab hmb G₁.isXor
              (hclass G₁.rhs G₁.rhs_lt) fun w => by rw [hg1 w, boolBin_comm, hLg, hrg2 w]
          · by_cases hRg : G₁.rhs = .gate r_g
            · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm5 hab hmb G₁.isXor
                (hclass G₁.lhs G₁.lhs_lt) fun w => by rw [hg1 w, hRg, hrg2 w]
            · have hLin_no_rg : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                  (∀ k, w_u = .gate k → k < r₁) → w_u ≠ .gate r_g →
                  LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hne => by
                rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                · exact .obsBit p fun w => I.tr_obs w p
                · by_cases hj : j ∈ guessInIndices I.c
                  · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                    exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                  · obtain rfl : j = α₀ := huniq j hj
                    exact .seed1XorObs a i₀ ha5 hab fun w => by rw [I.tr_guess, h0 w]
                · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                    rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                · exact absurd rfl hne
              exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                (hLin_no_rg G₁.lhs G₁.lhs_lt hLg) (hLin_no_rg G₁.rhs G₁.rhs_lt hRg) hg1
      rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀in⟩ | ⟨q, hq⟩
      · have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
        rw [hp, wireClass_castAdd] at hwc; simp at hwc
      · have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
          have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
        have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
          obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
          exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
            have hw := h0 w; rw [hm w] at hw
            rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = (y ^^ (x ^^ y))) _ _
        have huniq : ∀ j ∉ guessInIndices I.c, j = α₀ := fun j hj =>
          Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega)
            j (Finset.mem_compl.mpr hj) α₀ (Finset.mem_compl.mpr hα₀)
        exact hkill_r1_of_a_m α₀ hα₀ huniq h0
      · have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
        have hrg0 : ∀ w : u64, boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) =
            (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
          rw [← hrg_val w, ← hqeq, ← hq, huG0_eq w]
        by_cases h1 : j₁ ∈ guessInIndices I.c <;> by_cases h2 : j₂ ∈ guessInIndices I.c
        · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := hJw j₁ h1
          obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := hJw j₂ h2
          obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₁, m₂} i₀
            (by have := Finset.card_insert_le a {m₁, m₂}; have := Finset.card_le_two (a := m₁) (b := m₂); omega)
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ha5
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hm₁5
              · rw [Finset.mem_singleton.mp hp]; exact hm₂5)
          have hw := hrg0 w
          rw [hm₁ w, hm₂ w, hlow a (Finset.mem_insert_self a _),
            hlow m₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₁ _)),
            hlow m₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))),
            hi₀1] at hw
          revert hw; cases Gg.isXor <;> decide
        · obtain ⟨m₁, _, hm₁5, _, hm₁b, hm₁⟩ := hJw j₁ h1
          have huniq : ∀ j ∉ guessInIndices I.c, j = j₂ := fun j hj =>
            Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega)
              j (Finset.mem_compl.mpr hj) j₂ (Finset.mem_compl.mpr h2)
          cases his : Gg.isXor
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₁} i₀
              (Finset.card_le_two.trans (by decide))
              (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                              · exact ha5
                              · rw [Finset.mem_singleton.mp hp]; exact hm₁5)
            have hw := hrg0 w
            rw [his, boolBin_false, hm₁ w, hlow a (Finset.mem_insert_self a _),
              hlow m₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₁)),
              hi₀1, Bool.false_and] at hw
            exact Bool.noConfusion hw
          · have hj₂_eq : ∀ w : u64,
                I.digit w j₂ = (w.getLsbD a.val ^^ w.getLsbD m₁.val ^^ (I.obs w).getLsbD i₀.val) :=
              fun w => by
                have hw := hrg0 w; rw [his, boolBin_true, hm₁ w] at hw
                have key : ∀ x y z t : Bool, (x ^^ y) = (z ^^ t) → y = (z ^^ x ^^ t) := by decide
                exact key _ _ _ _ hw
            have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                (∀ k, w_u = .gate k → k < r₁) →
                (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
                (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                  ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
                (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, I.tr w w_u = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ w.getLsbD m₁.val ^^ (I.obs w).getLsbD i₀.val)) := by
              intro w_u hult
              rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
              · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
              · by_cases hj : j ∈ guessInIndices I.c
                · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                  exact Or.inr (Or.inl ⟨{m'}, by simp, by simpa using hm'b.symm,
                    by simpa using hm'5, fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]⟩)
                · obtain rfl : j = j₂ := huniq j hj
                  exact Or.inr (Or.inr (Or.inr fun w => by rw [I.tr_guess, hj₂_eq w]))
              · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm, by simpa using ha5, fun w hw => by
                  rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨a, hab, fun w => by rw [hrg_val w, hrg0 w]⟩))
            by_cases hLj : G₁.lhs = .input (Fin.natAdd 64 j₂)
            · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₁5 hab hm₁b G₁.isXor
                (hclass G₁.rhs G₁.rhs_lt) fun w => by rw [hg1 w, boolBin_comm, hLj, I.tr_guess, hj₂_eq w]
            · by_cases hRj : G₁.rhs = .input (Fin.natAdd 64 j₂)
              · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₁5 hab hm₁b G₁.isXor
                  (hclass G₁.lhs G₁.lhs_lt) fun w => by rw [hg1 w, hRj, I.tr_guess, hj₂_eq w]
              · have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, w_u = .gate k → k < r₁) → w_u ≠ .input (Fin.natAdd 64 j₂) →
                    LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hne => by
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact .obsBit p fun w => I.tr_obs w p
                  · by_cases hj : j ∈ guessInIndices I.c
                    · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                      exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                        rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                    · exact absurd (congrArg (fun x => Wire.input (Fin.natAdd 64 x)) (huniq j hj)) hne
                  · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                      rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                  · exact .seed1XorObs a i₀ ha5 hab fun w => by rw [hrg_val w, hrg0 w]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hLin G₁.lhs G₁.lhs_lt hLj) (hLin G₁.rhs G₁.rhs_lt hRj) hg1
        · obtain ⟨m₂, _, hm₂5, _, hm₂b, hm₂⟩ := hJw j₂ h2
          have huniq : ∀ j ∉ guessInIndices I.c, j = j₁ := fun j hj =>
            Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega)
              j (Finset.mem_compl.mpr hj) j₁ (Finset.mem_compl.mpr h1)
          cases his : Gg.isXor
          · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₂} i₀
              (Finset.card_le_two.trans (by decide))
              (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                              · exact ha5
                              · rw [Finset.mem_singleton.mp hp]; exact hm₂5)
            have hw := hrg0 w
            rw [his, boolBin_false, hm₂ w, hlow a (Finset.mem_insert_self a _),
              hlow m₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)),
              hi₀1, Bool.and_false] at hw
            exact Bool.noConfusion hw
          · have hj₁_eq : ∀ w : u64,
                I.digit w j₁ = (w.getLsbD a.val ^^ w.getLsbD m₂.val ^^ (I.obs w).getLsbD i₀.val) :=
              fun w => by
                have hw := hrg0 w; rw [his, boolBin_true, hm₂ w] at hw
                have key : ∀ x y z t : Bool, (x ^^ y) = (z ^^ t) → x = (z ^^ y ^^ t) := by decide
                exact key _ _ _ _ hw
            have hclass : ∀ (w_u : Wire (64 + digitWidth I.rs) I.c.size),
                (∀ k, w_u = .gate k → k < r₁) →
                (∃ q : Fin 64, ∀ w, I.tr w w_u = (I.obs w).getLsbD q.val) ∨
                (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ b ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
                  ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → I.tr w w_u = false) ∨
                (∃ a₃ : Fin 64, a₃ ≠ b ∧ ∀ w, I.tr w w_u = (w.getLsbD a₃.val ^^ (I.obs w).getLsbD i₀.val)) ∨
                (∀ w, I.tr w w_u = (w.getLsbD a.val ^^ w.getLsbD m₂.val ^^ (I.obs w).getLsbD i₀.val)) := by
              intro w_u hult
              rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
              · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
              · by_cases hj : j ∈ guessInIndices I.c
                · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                  exact Or.inr (Or.inl ⟨{m'}, by simp, by simpa using hm'b.symm,
                    by simpa using hm'5, fun w hw => by
                      rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]⟩)
                · obtain rfl : j = j₁ := huniq j hj
                  exact Or.inr (Or.inr (Or.inr fun w => by rw [I.tr_guess, hj₁_eq w]))
              · exact Or.inr (Or.inl ⟨{a}, by simp, by simpa using hab.symm, by simpa using ha5, fun w hw => by
                  rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨a, hab, fun w => by rw [hrg_val w, hrg0 w]⟩))
            by_cases hLj : G₁.lhs = .input (Fin.natAdd 64 j₁)
            · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₂5 hab hm₂b G₁.isXor
                (hclass G₁.rhs G₁.rhs_lt) fun w => by rw [hg1 w, boolBin_comm, hLj, I.tr_guess, hj₁_eq w]
            · by_cases hRj : G₁.rhs = .input (Fin.natAdd 64 j₁)
              · exact linTerm_bin_seed2XorObs_ne_highBit I.hobs hb5 ha5 hm₂5 hab hm₂b G₁.isXor
                  (hclass G₁.lhs G₁.lhs_lt) fun w => by rw [hg1 w, hRj, I.tr_guess, hj₁_eq w]
              · have hLin : ∀ w_u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, w_u = .gate k → k < r₁) → w_u ≠ .input (Fin.natAdd 64 j₁) →
                    LinTerm I.obs b (fun w => I.tr w w_u) := fun w_u hult hne => by
                  rcases hwire1 w_u hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
                  · exact .obsBit p fun w => I.tr_obs w p
                  · by_cases hj : j ∈ guessInIndices I.c
                    · obtain ⟨m', _, hm'5, _, hm'b, hm'⟩ := hJw j hj
                      exact .seedZero {m'} (by simp) (by simpa using hm'b.symm) (by simpa using hm'5) fun w hw => by
                        rw [I.tr_guess, hm' w, hw m' (Finset.mem_singleton_self m')]
                    · exact absurd (congrArg (fun x => Wire.input (Fin.natAdd 64 x)) (huniq j hj)) hne
                  · exact .seedZero {a} (by simp) (by simpa using hab.symm) (by simpa using ha5) fun w hw => by
                      rw [I.tr_gate_of_output hoa w, hw a (Finset.mem_singleton_self a)]
                  · exact .seed1XorObs a i₀ ha5 hab fun w => by rw [hrg_val w, hrg0 w]
                exact linTerm_bin_ne_highBit I.hobs hb5 G₁.isXor
                  (hLin G₁.lhs G₁.lhs_lt hLj) (hLin G₁.rhs G₁.rhs_lt hRj) hg1
        · have huniq : ∀ j ∉ guessInIndices I.c, j = j₁ := fun j hj =>
            Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega)
              j (Finset.mem_compl.mpr hj) j₁ (Finset.mem_compl.mpr h1)
          have hj12 : j₂ = j₁ := huniq j₂ h2
          cases his : Gg.isXor
          · exact hkill_r1_of_a_m j₁ h1 huniq fun w => by
              have hw := hrg0 w; rw [his, hj12, boolBin_false, Bool.and_self] at hw; exact hw
          · exact affine1_ne_highBit I.hobs i₀ a false ha5 fun w => by
              have hw := hrg0 w; rw [his, hj12, boolBin_true, Bool.xor_self] at hw
              rw [Bool.xor_false]
              exact (by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw
    · -- `58 < digitWidth I.rs`: every `α ∉ J` is forced to `false` whenever `∀ p ≥ 5, w[p] = true`!
      have hF_all : ∀ α ∉ guessInIndices I.c, ∀ w : u64,
          (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → I.digit w α = false :=
        fun α hα => (hForce α hα).resolve_left hW
      rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀in⟩ | ⟨q, hq⟩
      · have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
        rw [hp, wireClass_castAdd] at hwc; simp at hwc
      · by_cases hα₀ : α₀ ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hα₀
          exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
            have hw := hg0 w; rw [hα₀in, I.tr_guess, hm w] at hw; exact hw
        · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
          have hw := huG0_eq w
          rw [hα₀in, I.tr_guess, hF_all α₀ hα₀ w hall, hall a ha5, hi₀0] at hw
          exact Bool.noConfusion hw
      · have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
        have hrg0 : ∀ w : u64, boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) =
            (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
          rw [← hrg_val w, ← hqeq, ← hq, huG0_eq w]
        by_cases h1 : j₁ ∈ guessInIndices I.c <;> by_cases h2 : j₂ ∈ guessInIndices I.c
        · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := hJw j₁ h1
          obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := hJw j₂ h2
          obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₁, m₂} i₀
            (by have := Finset.card_insert_le a {m₁, m₂}; have := Finset.card_le_two (a := m₁) (b := m₂); omega)
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ha5
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hm₁5
              · rw [Finset.mem_singleton.mp hp]; exact hm₂5)
          have hw := hrg0 w
          rw [hm₁ w, hm₂ w, hlow a (Finset.mem_insert_self a _),
            hlow m₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₁ _)),
            hlow m₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))),
            hi₀1] at hw
          revert hw; cases Gg.isXor <;> decide
        · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := hJw j₁ h1
          cases his : Gg.isXor
          · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
            have hw := hrg0 w
            rw [his, boolBin_false, hF_all j₂ h2 w hall, Bool.and_false, hall a ha5, hi₀0] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w, hall, hi₀1⟩ := I.hobs.highAll_one_obs_true i₀
            have hw := hrg0 w
            rw [his, boolBin_true, hm₁ w, hall m₁ hm₁5, hF_all j₂ h2 w hall, hall a ha5, hi₀1] at hw
            exact Bool.noConfusion hw
        · obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := hJw j₂ h2
          cases his : Gg.isXor
          · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
            have hw := hrg0 w
            rw [his, boolBin_false, hF_all j₁ h1 w hall, Bool.false_and, hall a ha5, hi₀0] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w, hall, hi₀1⟩ := I.hobs.highAll_one_obs_true i₀
            have hw := hrg0 w
            rw [his, boolBin_true, hm₂ w, hall m₂ hm₂5, hF_all j₁ h1 w hall, hall a ha5, hi₀1] at hw
            exact Bool.noConfusion hw
        · obtain ⟨w, hall, hi₀0, _⟩ := I.hobs.highAll_one_obs_zero_zero i₀ i₀
          have hw := hrg0 w
          rw [hF_all j₁ h1 w hall, hF_all j₂ h2 w hall, hall a ha5, hi₀0] at hw
          revert hw; cases Gg.isXor <;> decide


/-! ### Case 2b′: OneSlack with `O_o = 5` and no guess gate

Once an output gate pins the missing digit, every input of the later gates is an observation bit,
a high seed bit, the pinned digit, or one more gate over those. The lemmas below kill a target bit
computed from such inputs. -/

/-- Transport a predicate on seed functions along a pointwise equality. -/
lemma pred_of_pointwise {p : (u64 → Bool) → Prop} {f g : u64 → Bool} (hf : p f)
    (h : ∀ w, g w = f w) : p g := by
  rwa [show g = f from funext h]

lemma highPair_ge {x y : Fin 64} (hx : 5 ≤ x.val) (hy : 5 ≤ y.val) :
    ∀ p ∈ ({x, y} : Finset (Fin 64)), 5 ≤ p.val := fun p hp => by
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hx
  · rw [Finset.mem_singleton.mp hp]; exact hy

lemma highPair_notMem {x y Q : Fin 64} (hxQ : x ≠ Q) (hyQ : y ≠ Q) :
    Q ∉ ({x, y} : Finset (Fin 64)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hxQ.symm, hyQ.symm⟩

/-- A function that vanishes once two high seed bits `x, y ≠ Q` are cleared is a `LinTerm`. -/
lemma LinTerm.seedZero₂ {obs : u64 → u64} {Q x y : Fin 64} (hx5 : 5 ≤ x.val) (hy5 : 5 ≤ y.val)
    (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    LinTerm obs Q f :=
  .seedZero {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (Finset.mem_insert_self x _))
      (hw y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

/-- An observation bit, or a high seed bit other than the target `Q`. -/
inductive SeedObsAtom (obs : u64 → u64) (Q : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (s : Fin 64) : (∀ w, f w = (obs w).getLsbD s.val) → SeedObsAtom obs Q f
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ Q → (∀ w, f w = w.getLsbD m.val) → SeedObsAtom obs Q f

/-- A `SeedObsAtom`, or the pinned digit `w[P] ⊕ obs[i]`. -/
def PinAtom (obs : u64 → u64) (P Q i : Fin 64) (f : u64 → Bool) : Prop :=
  SeedObsAtom obs Q f ∨ ∀ w, f w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)

lemma SeedObsAtom.linTerm {obs : u64 → u64} {Q : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : LinTerm obs Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm =>
    exact .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [hm w, hw m (Finset.mem_singleton_self m)]

lemma PinAtom.linTerm {obs : u64 → u64} {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hPQ : P ≠ Q)
    {f : u64 → Bool} (hf : PinAtom obs P Q i f) : LinTerm obs Q f :=
  hf.elim SeedObsAtom.linTerm fun hp => .seed1XorObs P i hP5 hPQ hp

/-- Two seed/observation atoms XOR to a `LinTerm`: two observation bits give `obsXor`, a seed bit
and an observation bit give `seed1XorObs`, and two seed bits vanish once both are cleared. -/
lemma SeedObsAtom.xor_linTerm {obs : u64 → u64} {Q : Fin 64} {f g : u64 → Bool}
    (hf : SeedObsAtom obs Q f) (hg : SeedObsAtom obs Q g) :
    LinTerm obs Q (fun w => f w ^^ g w) := by
  cases hf with
  | obsBit s hs =>
    cases hg with
    | obsBit t ht => exact .obsXor s t fun w => by rw [hs w, ht w]
    | seed m hm5 hmQ hm =>
      exact .seed1XorObs m s hm5 hmQ fun w => by rw [hs w, hm w, Bool.xor_comm]
  | seed m hm5 hmQ hm =>
    cases hg with
    | obsBit t ht => exact .seed1XorObs m t hm5 hmQ fun w => by rw [hm w, ht w]
    | seed m' hm'5 hm'Q hm' =>
      exact LinTerm.seedZero₂ hm5 hm'5 hmQ hm'Q fun w h1 h2 => by
        rw [hm w, hm' w, h1, h2, Bool.xor_false]

/-- `w[Q]` is not the XOR of three atoms. Two of them always combine into a `LinTerm`: either two
seed/observation atoms, or two copies of the pinned digit, which cancel. -/
lemma pinAtom_xor3_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = (a w ^^ b w ^^ g w)) : False := by
  have hkill : ∀ {x y z : u64 → Bool}, PinAtom obs P Q i x → SeedObsAtom obs Q y →
      SeedObsAtom obs Q z → (∀ w, w.getLsbD Q.val = boolBin true (x w) (y w ^^ z w)) → False :=
    fun hx hy hz => linTerm_bin_ne_highBit hobs hQ5 true (hx.linTerm hP5 hPQ) (hy.xor_linTerm hz)
  have hcancel : ∀ x y : Bool, (x ^^ y ^^ x) = y := by decide
  have hrot : ∀ x y z : Bool, (x ^^ y ^^ z) = (z ^^ (x ^^ y)) := by decide
  have hswap : ∀ x y z : Bool, (x ^^ y ^^ z) = (y ^^ (x ^^ z)) := by decide
  rcases hb with hb | hb <;> rcases hg with hg | hg
  · exact hkill ha hb hg fun w => by rw [heq w, boolBin_true, Bool.xor_assoc]
  · rcases ha with ha | ha
    · exact hkill (Or.inr hg) ha hb fun w => by rw [heq w, boolBin_true, hrot]
    · exact linTerm_ne_highBit hobs hQ5 hb.linTerm fun w => by
        rw [heq w, ha w, hg w, hcancel]
  · rcases ha with ha | ha
    · exact hkill (Or.inr hb) ha hg fun w => by rw [heq w, boolBin_true, hswap]
    · exact linTerm_ne_highBit hobs hQ5 hg.linTerm fun w => by
        rw [heq w, ha w, hb w, Bool.xor_self, Bool.false_xor]
  · exact linTerm_ne_highBit hobs hQ5 (ha.linTerm hP5 hPQ) fun w => by
      rw [heq w, hb w, hg w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- `w[Q]` is not a gate over `a ∘ b` and `g`, for atoms `a, b, g`. If the top gate is AND, set
`g` to `0` while `w[Q] = 1`. XOR over XOR is `pinAtom_xor3_ne_highBit`. XOR over `a ∧ b` splits by
the factors. A seed-bit factor makes `a ∧ b` vanish together with that bit. Two observation bits
give an observation AND, and two pinned factors give `α` itself; both are `LinTerm`s. A mixed
product `obs[s] ∧ α` is killed by an existing observation fact. -/
lemma pinAtom_depth2_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b g : u64 → Bool}
    (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b) (hg : PinAtom obs P Q i g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (boolBin isX₁ (a w) (b w)) (g w)) : False := by
  -- On a seed with all high bits `1` and `obs[i] = 1`, the pinned digit is `0` but `w[Q] = 1`.
  obtain ⟨w₁, hall₁, hi₁⟩ := hobs.highAll_one_obs_true i
  have hpin₁ : ∀ {f : u64 → Bool}, (∀ w, f w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) →
      f w₁ = false := fun hf => by rw [hf w₁, hall₁ P hP5, hi₁, Bool.xor_self]
  cases isX₂
  · rcases hg with (⟨s, hs⟩ | ⟨m, _, hmQ, hm⟩) | hg
    · exact hobs.obs_and_ne_highBit s Q hQ5 (fun w => boolBin isX₁ (a w) (b w)) fun w => by
        rw [heq w, boolBin_false, hs w, Bool.and_comm]
    · exact highBit_ne_bit_and hmQ (fun w => boolBin isX₁ (a w) (b w)) fun w => by
        rw [heq w, boolBin_false, hm w, Bool.and_comm]
    · have hw := heq w₁
      rw [boolBin_false, hpin₁ hg, Bool.and_false, hall₁ Q hQ5] at hw
      exact Bool.noConfusion hw
  cases isX₁
  swap
  · exact pinAtom_xor3_ne_highBit hobs hP5 hQ5 hPQ ha hb hg fun w => by
      rw [heq w, boolBin_true, boolBin_true]
  have heq' : ∀ w, w.getLsbD Q.val = ((a w && b w) ^^ g w) := fun w => by
    rw [heq w, boolBin_true, boolBin_false]
  -- A seed factor `w[x]` makes `a ∧ b` vanish whenever `w[x] = 0`.
  have hseed : ∀ x : Fin 64, 5 ≤ x.val → x ≠ Q →
      (∀ w : u64, w.getLsbD x.val = false → (a w && b w) = false) → False := by
    intro x hx5 hxQ hZ
    rcases hg with (⟨r, hr⟩ | ⟨m, _, hmQ, hm⟩) | hg
    · exact hobs.obs_bin_zeroOnLow_ne_highBit hQ5 true (fun w => a w && b w) {x} (by simp)
        (by simpa using hx5) (fun w hw => hZ w (hw x (Finset.mem_singleton_self x))) fun w => by
          rw [heq' w, hr w, boolBin_true, Bool.xor_comm]
    · have hw := heq' (BitVec.twoPow 64 Q.val)
      rw [hZ _ (by rw [twoPow_getLsbD, decide_eq_false hxQ]), hm, twoPow_getLsbD, twoPow_getLsbD,
        decide_eq_false hmQ, decide_eq_true rfl] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true {Q, P, x} i
        (Finset.card_le_three.trans (by norm_num)) (fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact hQ5
          · exact hP5
          · exact hx5)
      have hw := heq' w
      rw [hZ w (hlow x (by simp)), hg w, hlow Q (by simp), hlow P (by simp), hi] at hw
      exact Bool.noConfusion hw
  -- A product `obs[s] ∧ α`.
  have hobsPin : ∀ (s : Fin 64) {y z : u64 → Bool}, (∀ w, y w = (obs w).getLsbD s.val) →
      (∀ w, z w = (w.getLsbD P.val ^^ (obs w).getLsbD i.val)) →
      (∀ w, w.getLsbD Q.val = ((y w && z w) ^^ g w)) → False := by
    intro s y z hy hz hyz
    rcases hg with (⟨r, hr⟩ | ⟨m, hm5, hmQ, hm⟩) | hg
    · exact obs_xor_and_ne_highBit hobs false r s Q hQ5 z fun w => by
        rw [hyz w, hr w, hy w, Bool.xor_false, Bool.xor_comm]
    · exact obs_and_ne_xor_highBits hobs s Q m hmQ.symm hQ5 hm5 z fun w => by
        rw [hyz w, hm w, hy w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have hw := hyz w₁
      rw [hpin₁ hz, Bool.and_false, hpin₁ hg, hall₁ Q hQ5] at hw
      exact Bool.noConfusion hw
  rcases ha with (⟨s, hs⟩ | ⟨x, hx5, hxQ, hx⟩) | ha
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact linTerm_bin_ne_highBit hobs hQ5 true
        (LinTerm.obsAnd (f := fun w => a w && b w) s t fun w => by rw [hs w, ht w])
        (hg.linTerm hP5 hPQ) fun w => by rw [heq' w, boolBin_true]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact hobsPin s hs hb heq'
  · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.false_and]
  · rcases hb with (⟨t, ht⟩ | ⟨x, hx5, hxQ, hx⟩) | hb
    · exact hobsPin t ht ha fun w => by rw [heq' w, Bool.and_comm]
    · exact hseed x hx5 hxQ fun w hw => by rw [hx w, hw, Bool.and_false]
    · exact linTerm_bin_ne_highBit hobs hQ5 true (PinAtom.linTerm hP5 hPQ (Or.inr ha))
        (hg.linTerm hP5 hPQ) fun w => by rw [heq' w, boolBin_true, ha w, hb w, Bool.and_self]

/-- `w[Q]` is not a gate whose inputs are atoms or one fixed gate `a ∘ b` over atoms: two atoms
are `LinTerm`s, one copy of `a ∘ b` is `pinAtom_depth2_ne_highBit`, and two copies collapse to
`0` (XOR) or to `a ∘ b` itself (AND). -/
lemma pinAtom_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₁ isX₂ : Bool)
    {a b f g : u64 → Bool} (ha : PinAtom obs P Q i a) (hb : PinAtom obs P Q i b)
    (hf : PinAtom obs P Q i f ∨ ∀ w, f w = boolBin isX₁ (a w) (b w))
    (hg : PinAtom obs P Q i g ∨ ∀ w, g w = boolBin isX₁ (a w) (b w))
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact linTerm_bin_ne_highBit hobs hQ5 isX₂ (hf.linTerm hP5 hPQ) (hg.linTerm hP5 hPQ) heq
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hf fun w => by
      rw [heq w, hg w]; exact boolBin_comm _ _ _
  · exact pinAtom_depth2_ne_highBit hobs hP5 hQ5 hPQ isX₁ isX₂ ha hb hg fun w => by
      rw [heq w, hf w]
  · cases isX₂
    · exact linTerm_bin_ne_highBit hobs hQ5 isX₁ (ha.linTerm hP5 hPQ) (hb.linTerm hP5 hPQ)
        fun w => by rw [heq w, hf w, hg w, boolBin_false, Bool.and_self]
    · exact not_const_highBit Q false fun w => by
        rw [heq w, hf w, hg w, boolBin_true, Bool.xor_self]

/-- Inputs that `linTerm_bin_seed2XorObs_ne_highBit` accepts next to `w[a₁] ⊕ w[a₂] ⊕ obs[p]`,
together with that expression itself. -/
inductive Seed2Partner (obs : u64 → u64) (Q a₁ a₂ p : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (q : Fin 64) : (∀ w, f w = (obs w).getLsbD q.val) → Seed2Partner obs Q a₁ a₂ p f
  | seedZero (S : Finset (Fin 64)) : S.card ≤ 2 → Q ∉ S → (∀ x ∈ S, 5 ≤ x.val) →
      (∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) → Seed2Partner obs Q a₁ a₂ p f
  | seed1XorObs (a₃ : Fin 64) : 5 ≤ a₃.val → a₃ ≠ Q →
      (∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) → Seed2Partner obs Q a₁ a₂ p f
  | self : (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) →
      Seed2Partner obs Q a₁ a₂ p f

/-- `w[Q]` is not a gate over two `Seed2Partner`s. If either input is `w[a₁] ⊕ w[a₂] ⊕ obs[p]`
this is `linTerm_bin_seed2XorObs_ne_highBit`; otherwise both inputs are `LinTerm`s. -/
lemma seed2Partner_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {Q a₁ a₂ p : Fin 64} (hQ5 : 5 ≤ Q.val) (ha₁5 : 5 ≤ a₁.val) (ha₂5 : 5 ≤ a₂.val)
    (ha₁Q : a₁ ≠ Q) (ha₂Q : a₂ ≠ Q) (isX : Bool) {f g : u64 → Bool}
    (hf : Seed2Partner obs Q a₁ a₂ p f) (hg : Seed2Partner obs Q a₁ a₂ p g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX (f w) (g w)) : False := by
  have hshape : ∀ {f : u64 → Bool}, Seed2Partner obs Q a₁ a₂ p f →
      (∃ q : Fin 64, ∀ w, f w = (obs w).getLsbD q.val) ∨
      (∃ S : Finset (Fin 64), S.card ≤ 2 ∧ Q ∉ S ∧ (∀ x ∈ S, 5 ≤ x.val) ∧
        ∀ w, (∀ x ∈ S, w.getLsbD x.val = false) → f w = false) ∨
      (∃ a₃ : Fin 64, a₃ ≠ Q ∧ ∀ w, f w = (w.getLsbD a₃.val ^^ (obs w).getLsbD p.val)) ∨
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) := by
    intro f hf
    cases hf with
    | obsBit q hq => exact Or.inl ⟨q, hq⟩
    | seedZero S hS hQS hS5 hZ => exact Or.inr (Or.inl ⟨S, hS, hQS, hS5, hZ⟩)
    | seed1XorObs a₃ _ ha₃Q ha₃ => exact Or.inr (Or.inr (Or.inl ⟨a₃, ha₃Q, ha₃⟩))
    | self hs => exact Or.inr (Or.inr (Or.inr hs))
  have hlin : ∀ {f : u64 → Bool}, Seed2Partner obs Q a₁ a₂ p f →
      (∀ w, f w = (w.getLsbD a₁.val ^^ w.getLsbD a₂.val ^^ (obs w).getLsbD p.val)) ∨
        LinTerm obs Q f := by
    intro f hf
    cases hf with
    | obsBit q hq => exact Or.inr (.obsBit q hq)
    | seedZero S hS hQS hS5 hZ => exact Or.inr (.seedZero S hS hQS hS5 hZ)
    | seed1XorObs a₃ ha₃5 ha₃Q ha₃ => exact Or.inr (.seed1XorObs a₃ p ha₃5 ha₃Q ha₃)
    | self hs => exact Or.inl hs
  rcases hlin hg with hg' | hg'
  · exact linTerm_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX (hshape hf)
      fun w => by rw [heq w, hg' w]
  · rcases hlin hf with hf' | hf'
    · exact linTerm_bin_seed2XorObs_ne_highBit hobs hQ5 ha₁5 ha₂5 ha₁Q ha₂Q isX (hshape hg)
        fun w => by rw [heq w, hf' w]; exact boolBin_comm _ _ _
    · exact linTerm_bin_ne_highBit hobs hQ5 isX hf' hg' heq

/-- If the first output gate is `w[P] = X ⊕ α` for an observation gate `X = obs[p] ∘ obs[q]`, the
digit is pinned as `α = w[P] ⊕ X`. A later gate `w[Q] = f ∘ α` is impossible when `f` is `α`,
`X`, an observation bit, or a high seed bit. Under AND, `f` alone must copy `w[Q]`, except
`f = α`, where `w[Q] = w[P] ⊕ X`. Under XOR, `f = α` gives `0`, `f = X` gives `w[P]`, a seed bit
gives `w[Q] ⊕ w[P] ⊕ w[m] = X`, which fails when all high bits are `1` and `X = 0`, and an
observation bit gives `w[Q] ⊕ w[P] = obs[r] ⊕ X`, which fails on a seed with `w[Q] = w[P] = 0`. -/
lemma obsGatePin_bin_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX isX₂ : Bool)
    {f z : u64 → Bool}
    (hz : ∀ w, z w = (w.getLsbD P.val ^^
      boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hf : (∀ w, f w = z w) ∨
      (∀ w, f w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q f)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (z w)) : False := by
  have hcancel : ∀ x y : Bool, y = ((x ^^ y) ^^ x) := by decide
  have hQPcard : ({Q, P} : Finset (Fin 64)).card ≤ 2 := Finset.card_le_two
  have hQPhigh := highPair_ge hQ5 hP5
  cases isX₂
  · rcases hf with hf | hf | (⟨r, hr⟩ | ⟨m, _, hmQ, hm⟩)
    · -- `w[Q] = α = w[P] ⊕ X`
      have hQz : ∀ w : u64, w.getLsbD Q.val = z w := fun w => by
        rw [heq w, boolBin_false, hf w, Bool.and_self]
      cases isX
      · exact obs_and_ne_xor_highBits hobs p Q P hPQ.symm hQ5 hP5
          (fun w => (obs w).getLsbD q.val) fun w => by
            rw [hQz w, hz w, boolBin_false]; exact hcancel _ _
      · exact hobs.obs_xor_obs_ne_xor_highSeedBits p q Q P hQ5 hP5 hPQ.symm fun w => by
          rw [hQz w, hz w, boolBin_true]; exact hcancel _ _
    · cases isX
      · exact hobs.obs_and_ne_highBit p Q hQ5 (fun w => (obs w).getLsbD q.val && z w) fun w => by
          rw [heq w, hf w, boolBin_false, boolBin_false, Bool.and_assoc]
      · exact obs_xor_obs_and_ne_highBit hobs p q Q hQ5 z fun w => by
          rw [heq w, hf w, boolBin_false, boolBin_true]
    · exact hobs.obs_and_ne_highBit r Q hQ5 z fun w => by rw [heq w, boolBin_false, hr w]
    · exact highBit_ne_bit_and hmQ z fun w => by rw [heq w, boolBin_false, hm w]
  · rcases hf with hf | hf | (⟨r, hr⟩ | ⟨m, hm5, _, hm⟩)
    · exact not_const_highBit Q false fun w => by rw [heq w, boolBin_true, hf w, Bool.xor_self]
    · exact highBit_ne_boolBin_bits hPQ hPQ false fun w => by
        rw [heq w, boolBin_true, hf w, hz w, boolBin_false, Bool.and_self]
        exact (by decide : ∀ x y : Bool, (y ^^ (x ^^ y)) = x) _ _
    · -- `w[Q] ⊕ w[P] = obs[r] ⊕ X`
      have hQP : ∀ w : u64, (w.getLsbD Q.val ^^ w.getLsbD P.val) =
          ((obs w).getLsbD r.val ^^ boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) :=
        fun w => by
          rw [heq w, boolBin_true, hr w, hz w]
          exact (by decide : ∀ x y z : Bool, (x ^^ (y ^^ z) ^^ y) = (x ^^ z)) _ _ _
      have hpair : ∀ t : Fin 64,
          (∀ w : u64, (w.getLsbD Q.val ^^ w.getLsbD P.val) = (obs w).getLsbD t.val) → False :=
        fun t ht => obs_ne_xor_seedBits hobs t Q P hPQ.symm fun w => (ht w).symm
      have hsame : (∀ w : u64, (w.getLsbD Q.val ^^ w.getLsbD P.val) = false) → False := fun h0 =>
        highBit_ne_boolBin_bits hPQ hPQ false fun w => by
          rw [boolBin_false, Bool.and_self]
          exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ (h0 w)
      cases isX
      · by_cases hrp : r = p
        · subst hrp
          by_cases hqr : q = r
          · subst hqr
            exact hsame fun w => by rw [hQP w, boolBin_false, Bool.and_self, Bool.xor_self]
          · obtain ⟨w, hlow, h1, h0⟩ :=
              hobs.highBits_zero_obs_true_false {Q, P} r q hQPcard hQPhigh (Ne.symm hqr)
            have hw := hQP w
            rw [hlow Q (by simp), hlow P (by simp), boolBin_false, h1, h0] at hw
            exact Bool.noConfusion hw
        · obtain ⟨w, hlow, h1, h0⟩ :=
            hobs.highBits_zero_obs_true_false {Q, P} r p hQPcard hQPhigh hrp
          have hw := hQP w
          rw [hlow Q (by simp), hlow P (by simp), boolBin_false, h1, h0] at hw
          exact Bool.noConfusion hw
      · by_cases hrp : r = p
        · subst hrp
          exact hpair q fun w => by rw [hQP w, boolBin_true, ← Bool.xor_assoc, Bool.xor_self,
            Bool.false_xor]
        · by_cases hrq : r = q
          · subst hrq
            exact hpair p fun w => by
              rw [hQP w, boolBin_true]
              exact (by decide : ∀ x y : Bool, (x ^^ (y ^^ x)) = y) _ _
          · by_cases hpq : p = q
            · subst hpq
              exact hpair r fun w => by rw [hQP w, boolBin_true, Bool.xor_self, Bool.xor_false]
            · obtain ⟨w, hw⟩ := hobs.tripleXor_ne_xor_highBits Q P r p q hQ5 hP5 hrp hrq hpq
              exact hw (by rw [hQP w, boolBin_true, Bool.xor_assoc])
    · obtain ⟨w, hall, hp0, hq0⟩ := hobs.highAll_one_obs_zero_zero p q
      have hw := heq w
      rw [boolBin_true, hm w, hz w, hall Q hQ5, hall m hm5, hall P hP5, hp0, hq0] at hw
      revert hw; cases isX <;> decide

/-- A gate over two seed/observation atoms is a `LinTerm`: XOR is `SeedObsAtom.xor_linTerm`, and an
AND vanishes with any seed-bit factor or is an observation AND. -/
lemma SeedObsAtom.bin_linTerm {obs : u64 → u64} {Q : Fin 64} {f g : u64 → Bool}
    (hf : SeedObsAtom obs Q f) (hg : SeedObsAtom obs Q g) (isX : Bool) :
    LinTerm obs Q (fun w => boolBin isX (f w) (g w)) := by
  cases isX
  swap
  · simpa only [boolBin_true] using hf.xor_linTerm hg
  have hseed : ∀ m : Fin 64, 5 ≤ m.val → m ≠ Q →
      (∀ w : u64, w.getLsbD m.val = false → (f w && g w) = false) →
      LinTerm obs Q (fun w => boolBin false (f w) (g w)) := fun m hm5 hmQ hZ =>
    .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [boolBin_false]; exact hZ w (hw m (Finset.mem_singleton_self m))
  cases hf with
  | seed m hm5 hmQ hm => exact hseed m hm5 hmQ fun w hw => by rw [hm w, hw, Bool.false_and]
  | obsBit s hs =>
    cases hg with
    | seed m hm5 hmQ hm => exact hseed m hm5 hmQ fun w hw => by rw [hm w, hw, Bool.and_false]
    | obsBit t ht => exact .obsAnd s t fun w => by rw [boolBin_false, hs w, ht w]

/-- `w[T]` is not `x ∧ y` for a seed/observation atom `x`. -/
lemma SeedObsAtom.and_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs) {T : Fin 64}
    (hT5 : 5 ≤ T.val) {x : u64 → Bool} (hx : SeedObsAtom obs T x) (y : u64 → Bool) :
    ¬ ∀ w, w.getLsbD T.val = (x w && y w) := by
  intro h
  cases hx with
  | obsBit s hs => exact hobs.obs_and_ne_highBit s T hT5 y fun w => by rw [h w, hs w]
  | seed m _ hmT hm => exact highBit_ne_bit_and hmT y fun w => by rw [h w, hm w]

lemma SeedObsAtom.seed2Partner {obs : u64 → u64} {Q a₁ a₂ p : Fin 64} {f : u64 → Bool}
    (hf : SeedObsAtom obs Q f) : Seed2Partner obs Q a₁ a₂ p f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmQ hm =>
    exact .seedZero {m} (by simp) (by simpa using hmQ.symm) (by simpa using hm5) fun w hw => by
      rw [hm w, hw m (Finset.mem_singleton_self m)]

lemma Seed2Partner.seedZero₂ {obs : u64 → u64} {Q a₁ a₂ p x y : Fin 64} (hx5 : 5 ≤ x.val)
    (hy5 : 5 ≤ y.val) (hxQ : x ≠ Q) (hyQ : y ≠ Q) {f : u64 → Bool}
    (hf : ∀ w : u64, w.getLsbD x.val = false → w.getLsbD y.val = false → f w = false) :
    Seed2Partner obs Q a₁ a₂ p f :=
  .seedZero {x, y} Finset.card_le_two (highPair_notMem hxQ hyQ) (highPair_ge hx5 hy5) fun w hw =>
    hf w (hw x (Finset.mem_insert_self x _))
      (hw y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

/-- `obsGatePin_bin_ne_highBit` with the pinned digit `z` as either input, or as neither (then both
inputs are `LinTerm`s). -/
lemma obsGatePin_gate_ne_highBit {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX isX₂ : Bool)
    {f g z : u64 → Bool}
    (hz : ∀ w, z w = (w.getLsbD P.val ^^
      boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hf : (∀ w, f w = z w) ∨
      (∀ w, f w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q f)
    (hg : (∀ w, g w = z w) ∨
      (∀ w, g w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      SeedObsAtom obs Q g)
    (heq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hlin : ∀ {x : u64 → Bool},
      ((∀ w, x w = boolBin isX ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        SeedObsAtom obs Q x) → LinTerm obs Q x := fun hx =>
    hx.elim (pred_of_pointwise ((SeedObsAtom.obsBit p fun _ => rfl).bin_linTerm
      (.obsBit q fun _ => rfl) isX)) SeedObsAtom.linTerm
  rcases hg with hg | hg
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz hf fun w => by rw [heq w, hg w]
  rcases hf with hf | hf
  · exact obsGatePin_bin_ne_highBit hobs hP5 hQ5 hPQ isX isX₂ hz (Or.inr hg) fun w => by
      rw [heq w, hf w, boolBin_comm]
  · exact linTerm_bin_ne_highBit hobs hQ5 isX₂ (hlin hf) (hlin hg) heq

/-- An input of the decoder other than a missing digit: an observation bit, or a guessed high seed
bit, which is neither of the two target bits `P, Q`. -/
inductive BaseAtom (obs : u64 → u64) (P Q : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (s : Fin 64) : (∀ w, f w = (obs w).getLsbD s.val) → BaseAtom obs P Q f
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ P → m ≠ Q → (∀ w, f w = w.getLsbD m.val) →
      BaseAtom obs P Q f

lemma BaseAtom.atomP {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : SeedObsAtom obs P f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 hmP _ hm => exact .seed m hm5 hmP hm

lemma BaseAtom.atomQ {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : SeedObsAtom obs Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 _ hmQ hm => exact .seed m hm5 hmQ hm

/-- The first mix gate is the output gate `w[P] = L ∘ δ` of `P`, with `L = obs[p] ∘ obs[q]`. An AND
gate is impossible, and so is a guessed seed bit `δ = w[m]`; so the gate is XOR and `δ` is a
missing digit. -/
lemma outputFirst_pin {obs : u64 → u64} (hobs : EvenParityObsProps obs) {P p q : Fin 64}
    (hP5 : 5 ≤ P.val) (isXL isX₀ : Bool) (D : (u64 → Bool) → Prop) {δ : u64 → Bool}
    (hδ : D δ ∨ ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ P ∧ ∀ w, δ w = w.getLsbD m.val)
    (hPeq : ∀ w, w.getLsbD P.val =
      boolBin isX₀ (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) (δ w)) :
    isX₀ = true ∧ D δ := by
  have hxor : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  cases isX₀
  · exfalso
    cases isXL
    · exact hobs.obs_and_ne_highBit p P hP5 (fun w => (obs w).getLsbD q.val && δ w) fun w => by
        rw [hPeq w, boolBin_false, boolBin_false, Bool.and_assoc]
    · exact obs_xor_obs_and_ne_highBit hobs p q P hP5 δ fun w => by
        rw [hPeq w, boolBin_false, boolBin_true]
  rcases hδ with hδ | ⟨m, hm5, hmP, hm⟩
  · exact ⟨rfl, hδ⟩
  exfalso
  cases isXL
  · exact obs_and_ne_xor_highBits hobs p P m hmP.symm hP5 hm5 (fun w => (obs w).getLsbD q.val)
      fun w => by rw [hPeq w, boolBin_true, boolBin_false, hm w]; exact hxor _ _
  · exact hobs.obs_xor_obs_ne_xor_highSeedBits p q P m hP5 hm5 hmP.symm fun w => by
      rw [hPeq w, boolBin_true, boolBin_true, hm w]; exact hxor _ _

/-- The first mix gate is the output gate of `P` and has pinned the missing digit as
`α = w[P] ⊕ L`, for `L = obs[p] ∘ obs[q]`. The other inputs of `Q` are atoms, `α`, `w[P]`, and the
value of the one remaining gate `X`. If `L` is that gate, this is `obsGatePin_gate_ne_highBit`.
Otherwise `L = obs[p]`, `α` is a pinned atom, and `X` is a constant, an observation gate, or a gate
over pinned atoms. -/
lemma outputFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q p q : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isXL isX₂ : Bool)
    {α X f g : u64 → Bool}
    (hPeq : ∀ w, w.getLsbD P.val =
      (boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val) ^^ α w))
    (hX : (∀ w, X w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (p = q ∧ isXL = false ∧ (LinTerm obs Q X ∨ ∃ (isXN : Bool) (a b : u64 → Bool),
        (BaseAtom obs P Q a ∨ (∀ w, a w = α w) ∨ ∀ w, a w = w.getLsbD P.val) ∧
        (BaseAtom obs P Q b ∨ (∀ w, b w = α w) ∨ ∀ w, b w = w.getLsbD P.val) ∧
        ∀ w, X w = boolBin isXN (a w) (b w))))
    (hf : BaseAtom obs P Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = w.getLsbD P.val) ∨
      ∀ w, f w = X w)
    (hg : BaseAtom obs P Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = w.getLsbD P.val) ∨
      ∀ w, g w = X w)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, BaseAtom obs P Q x → C x) → C α →
      C (fun w => w.getLsbD P.val) → C X → C f ∧ C g := by
    intro C hB hα hP' hX'
    have key : ∀ {x : u64 → Bool}, (BaseAtom obs P Q x ∨ (∀ w, x w = α w) ∨
        (∀ w, x w = w.getLsbD P.val) ∨ ∀ w, x w = X w) → C x := by
      intro x hx
      rcases hx with hx | hx | hx | hx
      · exact hB x hx
      · exact pred_of_pointwise hα hx
      · exact pred_of_pointwise hP' hx
      · exact pred_of_pointwise hX' hx
    exact ⟨key hf, key hg⟩
  have hαe : ∀ w, α w = (w.getLsbD P.val ^^
      boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) := fun w => by
    rw [hPeq w]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  rcases hX with hX | ⟨rfl, rfl, hX⟩
  · obtain ⟨hCf, hCg⟩ := hcls (fun x => (∀ w, x w = α w) ∨
        (∀ w, x w = boolBin isXL ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        SeedObsAtom obs Q x)
      (fun x hx => Or.inr (Or.inr hx.atomQ)) (Or.inl fun _ => rfl) (Or.inr (Or.inr hPatom))
      (Or.inr (Or.inl hX))
    exact obsGatePin_gate_ne_highBit hobs hP5 hQ5 hPQ isXL isX₂ hαe hCf hCg hQeq
  have hαpin : PinAtom obs P Q p α := Or.inr fun w => by
    rw [hαe w, boolBin_false, Bool.and_self]
  have hatom : ∀ {a : u64 → Bool}, (BaseAtom obs P Q a ∨ (∀ w, a w = α w) ∨
      ∀ w, a w = w.getLsbD P.val) → PinAtom obs P Q p a := by
    intro a ha
    rcases ha with ha | ha | ha
    · exact Or.inl ha.atomQ
    · exact pred_of_pointwise hαpin ha
    · exact Or.inl (pred_of_pointwise hPatom ha)
  rcases hX with hX | ⟨isXN, a, b, ha, hb, hXe⟩
  · obtain ⟨hCf, hCg⟩ := hcls (LinTerm obs Q) (fun x hx => hx.atomQ.linTerm)
      (hαpin.linTerm hP5 hPQ) hPatom.linTerm hX
    exact linTerm_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  · obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q p x ∨ ∀ w, x w = boolBin isXN (a w) (b w))
      (fun x hx => Or.inl (Or.inl hx.atomQ)) (Or.inl hαpin) (Or.inl (Or.inl hPatom)) (Or.inr hXe)
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXN isX₂ (hatom ha) (hatom hb) hCf hCg hQeq

/-- The first mix gate `N = obs[i] ∘ δ` is not an output, and the guess width is at most `58`, so
`δ` is the one missing digit `α` or a guessed seed bit. The output gate of `P` reads two inputs among
atoms, `α`, and `N`; the output gate of `Q` may also read `w[P]`. Every way the gate of `P` can
produce `w[P]` either fails outright or pins `α` and `N` to forms for which no gate over the inputs
of `Q` produces `w[Q]`:
* `α` and `N` both become `LinTerm`s;
* `α` and `N` become pinned atoms `w[P] ⊕ obs[s]` or one gate over such atoms;
* or `α` and `N` become partners of a three-term XOR `w[P] ⊕ w[m] ⊕ obs[i]`. -/
lemma mixFirst_narrow_impossible {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {P Q i : Fin 64} (hP5 : 5 ≤ P.val) (hQ5 : 5 ≤ Q.val) (hPQ : P ≠ Q) (isX₀ isX₁ isX₂ : Bool)
    {α δ N u v f g : u64 → Bool}
    (hδ : (∀ w, δ w = α w) ∨
      ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧ m₀ ≠ P ∧ m₀ ≠ Q ∧ ∀ w, δ w = w.getLsbD m₀.val)
    (hN : ∀ w, N w = boolBin isX₀ ((obs w).getLsbD i.val) (δ w))
    (hu : BaseAtom obs P Q u ∨ (∀ w, u w = α w) ∨ ∀ w, u w = N w)
    (hv : BaseAtom obs P Q v ∨ (∀ w, v w = α w) ∨ ∀ w, v w = N w)
    (hPeq : ∀ w, w.getLsbD P.val = boolBin isX₁ (u w) (v w))
    (hf : BaseAtom obs P Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = N w) ∨
      ∀ w, f w = w.getLsbD P.val)
    (hg : BaseAtom obs P Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = N w) ∨
      ∀ w, g w = w.getLsbD P.val)
    (hQeq : ∀ w, w.getLsbD Q.val = boolBin isX₂ (f w) (g w)) : False := by
  have hPatom : SeedObsAtom obs Q (fun w => w.getLsbD P.val) := .seed P hP5 hPQ fun _ => rfl
  have hobsA : ∀ {T : Fin 64} (s : Fin 64), SeedObsAtom obs T (fun w => (obs w).getLsbD s.val) :=
    fun s => .obsBit s fun _ => rfl
  -- Any class of seed functions holding the atoms, `α` and `N` holds both inputs of `Q`.
  have hcls : ∀ C : (u64 → Bool) → Prop, (∀ x, SeedObsAtom obs Q x → C x) → C α → C N →
      C f ∧ C g := by
    intro C hA hα' hN'
    have key : ∀ {x : u64 → Bool}, (BaseAtom obs P Q x ∨ (∀ w, x w = α w) ∨
        (∀ w, x w = N w) ∨ ∀ w, x w = w.getLsbD P.val) → C x := by
      intro x hx
      rcases hx with hx | hx | hx | hx
      · exact hA x hx.atomQ
      · exact pred_of_pointwise hα' hx
      · exact pred_of_pointwise hN' hx
      · exact hA x (pred_of_pointwise hPatom hx)
    exact ⟨key hf, key hg⟩
  have finLin : LinTerm obs Q α → LinTerm obs Q N → False := fun hα' hN' => by
    obtain ⟨hCf, hCg⟩ := hcls (LinTerm obs Q) (fun x hx => hx.linTerm) hα' hN'
    exact linTerm_bin_ne_highBit hobs hQ5 isX₂ hCf hCg hQeq
  have finPin : ∀ (s : Fin 64) (isXg : Bool) {a b : u64 → Bool}, PinAtom obs P Q s a →
      PinAtom obs P Q s b → (PinAtom obs P Q s α ∨ ∀ w, α w = boolBin isXg (a w) (b w)) →
      (PinAtom obs P Q s N ∨ ∀ w, N w = boolBin isXg (a w) (b w)) → False := by
    intro s isXg a b ha hb hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (fun x => PinAtom obs P Q s x ∨ ∀ w, x w = boolBin isXg (a w) (b w))
      (fun x hx => Or.inl (Or.inl hx)) hα' hN'
    exact pinAtom_gate_ne_highBit hobs hP5 hQ5 hPQ isXg isX₂ ha hb hCf hCg hQeq
  have finSeed2 : ∀ (m p : Fin 64), 5 ≤ m.val → m ≠ Q → Seed2Partner obs Q P m p α →
      Seed2Partner obs Q P m p N → False := by
    intro m p hm5 hmQ hα' hN'
    obtain ⟨hCf, hCg⟩ := hcls (Seed2Partner obs Q P m p) (fun x hx => hx.seed2Partner) hα' hN'
    exact seed2Partner_gate_ne_highBit hobs hQ5 hP5 hm5 hPQ hmQ isX₂ hCf hCg hQeq
  have hNlin : SeedObsAtom obs Q δ → LinTerm obs Q N := fun hδA =>
    pred_of_pointwise ((hobsA i).bin_linTerm hδA isX₀) hN
  have hxor_cancel : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  -- `w[P] = α ∘ α`: XOR is constant, and AND makes `α = w[P]` an atom.
  have hαα : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (α w)) → False := fun h => by
    cases isX₁
    · have hαA : SeedObsAtom obs Q α :=
        pred_of_pointwise hPatom fun w => by rw [h w, boolBin_false, Bool.and_self]
      refine finLin hαA.linTerm (hNlin ?_)
      rcases hδ with hδ | ⟨m₀, hm5, _, hmQ, hm⟩
      · exact pred_of_pointwise hαA hδ
      · exact .seed m₀ hm5 hmQ hm
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
  -- `w[P] = N ∘ N`: only `N = w[P]` survives, so `w[P] = obs[i] ⊕ δ`. A seed bit `δ` is ruled out,
  -- and `δ = α` pins `α`.
  have hNN : (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (N w)) → False := fun h => by
    cases isX₁
    swap
    · exact not_const_highBit P false fun w => by rw [h w, boolBin_true, Bool.xor_self]
    have hPN : ∀ w, w.getLsbD P.val = boolBin isX₀ ((obs w).getLsbD i.val) (δ w) := fun w => by
      rw [h w, boolBin_false, Bool.and_self, hN w]
    cases isX₀
    · exact hobs.obs_and_ne_highBit i P hP5 δ fun w => by rw [hPN w, boolBin_false]
    rcases hδ with hδ | ⟨m₀, _, hmP, _, hm⟩
    · have hα : PinAtom obs P Q i α := Or.inr fun w => by
        rw [hPN w, boolBin_true, hδ w]
        exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
      exact finLin (hα.linTerm hP5 hPQ)
        (pred_of_pointwise hPatom.linTerm fun w => by rw [hN w, ← hPN w])
    · exact obs_ne_xor_seedBits hobs i P m₀ hmP.symm fun w => by
        rw [hPN w, boolBin_true, hm w]; exact hxor_cancel _ _
  -- `w[P] = α ∘ b` for an atom `b`: AND fails, so `α = w[P] ⊕ b`.
  have hαB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 α fun w => by
        rw [h w, boolBin_false, Bool.and_comm]
    have hα : ∀ w, α w = (w.getLsbD P.val ^^ b w) := fun w => by
      rw [h w, boolBin_true]; exact hxor_cancel _ _
    cases hb with
    | obsBit s hs =>
      -- `α` is pinned with `obs[s]`, and `N` is a gate over pinned atoms.
      have hαs : PinAtom obs P Q s α := Or.inr fun w => by rw [hα w, hs w]
      have hδs : PinAtom obs P Q s δ := by
        rcases hδ with hδ | ⟨m₀, hm5, _, hmQ, hm⟩
        · exact pred_of_pointwise hαs hδ
        · exact Or.inl (.seed m₀ hm5 hmQ hm)
      exact finPin s isX₀ (Or.inl (hobsA i)) hδs (Or.inl hαs) (Or.inr hN)
    | seed m hm5 _ hmQ hm =>
      -- `α = w[P] ⊕ w[m]` vanishes with `w[P], w[m]`.
      have hα0 : ∀ w : u64, w.getLsbD P.val = false → w.getLsbD m.val = false → α w = false :=
        fun w h1 h2 => by rw [hα w, hm w, h1, h2]; rfl
      rcases hδ with hδ | ⟨m₀, hm₀5, _, hm₀Q, hm₀⟩
      · cases isX₀
        · exact finLin (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ hα0)
            (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by
              rw [hN w, boolBin_false, hδ w, hα0 w h1 h2, Bool.and_false])
        · exact finSeed2 m i hm5 hmQ (Seed2Partner.seedZero₂ hP5 hm5 hPQ hmQ hα0)
            (.self fun w => by
              rw [hN w, boolBin_true, hδ w, hα w, hm w]
              exact (by decide : ∀ x y z : Bool, (z ^^ (x ^^ y)) = (x ^^ y ^^ z)) _ _ _)
      · exact finLin (LinTerm.seedZero₂ hP5 hm5 hPQ hmQ hα0) (hNlin (.seed m₀ hm₀5 hm₀Q hm₀))
  -- `w[P] = N ∘ b` for an atom `b`: AND fails, a seed bit `δ` makes the right side a `LinTerm`,
  -- `N = obs[i] ∧ α` is ruled out, and `N = obs[i] ⊕ α` pins `α` and `N`.
  have hNB : ∀ {b : u64 → Bool}, BaseAtom obs P Q b →
      (∀ w, w.getLsbD P.val = boolBin isX₁ (N w) (b w)) → False := fun {b} hb h => by
    cases isX₁
    · exact hb.atomP.and_ne_highBit hobs hP5 N fun w => by
        rw [h w, boolBin_false, Bool.and_comm]
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀P, _, hm₀⟩
    swap
    · exact linTerm_bin_ne_highBit hobs hP5 true
        (pred_of_pointwise ((hobsA i).bin_linTerm (.seed m₀ hm₀5 hm₀P hm₀) isX₀) hN)
        hb.atomP.linTerm h
    cases isX₀
    · cases hb with
      | obsBit s hs =>
        exact obs_xor_and_ne_highBit hobs false s i P hP5 α fun w => by
          rw [h w, boolBin_true, hN w, boolBin_false, hδ w, hs w]
          exact (by decide : ∀ x y : Bool, ((x ^^ false) ^^ y) = (y ^^ x)) _ _
      | seed m hm5 hmP _ hm =>
        exact obs_and_ne_xor_highBits hobs i P m hmP.symm hP5 hm5 α fun w => by
          rw [h w, boolBin_true, hN w, boolBin_false, hδ w, hm w]; exact hxor_cancel _ _
    · cases hb with
      | obsBit s hs =>
        -- `N = w[P] ⊕ obs[s]` is pinned, and `α = obs[i] ⊕ N` is a gate over pinned atoms.
        have hNs : PinAtom obs P Q s N := Or.inr fun w => by
          rw [h w, boolBin_true, hs w]; exact hxor_cancel _ _
        exact finPin s true (Or.inl (hobsA i)) hNs (Or.inr fun w => by
            rw [hN w, boolBin_true, boolBin_true, hδ w]
            exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _) (Or.inl hNs)
      | seed m hm5 _ hmQ hm =>
        -- `N = w[P] ⊕ w[m]` and `α = w[P] ⊕ w[m] ⊕ obs[i]`.
        have hNe : ∀ w, N w = (w.getLsbD P.val ^^ w.getLsbD m.val) := fun w => by
          rw [h w, boolBin_true, hm w]; exact hxor_cancel _ _
        refine finSeed2 m i hm5 hmQ (.self fun w => ?_)
          (Seed2Partner.seedZero₂ hP5 hm5 hPQ hmQ fun w h1 h2 => by rw [hNe w, h1, h2]; rfl)
        have hw := hN w
        rw [boolBin_true, hδ w, hNe w] at hw
        rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  -- `w[P] = α ∘ N`. With `δ = α` the gate is a fixed function of `α` and `obs[i]`, which two seeds
  -- with `w[P] = 1` refute. With `δ = w[m₀]`, AND gates fail and XOR gates pin `α` and `N`.
  have hαN : (∀ w, w.getLsbD P.val = boolBin isX₁ (α w) (N w)) → False := fun h => by
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀P, hm₀Q, hm₀⟩
    · obtain ⟨w₁, hP₁, hi₁⟩ := hobs.highBit_one_obs_true hP5 i
      obtain ⟨w₂, hP₂, hi₂⟩ := hobs.highBits_one_obs_false {P} i (by simp) (by simpa using hP5)
      have h1 := h w₁
      have h2 := h w₂
      rw [hN w₁, hδ w₁, hP₁, hi₁] at h1
      rw [hN w₂, hδ w₂, hP₂ P (Finset.mem_singleton_self P), hi₂] at h2
      exact (by decide : ∀ x₀ x₁ a b : Bool, true = boolBin x₁ a (boolBin x₀ true a) →
        true = boolBin x₁ b (boolBin x₀ false b) → False) isX₀ isX₁ _ _ h1 h2
    cases isX₁ <;> cases isX₀
    · exact highBit_ne_bit_and hm₀P (fun w => α w && (obs w).getLsbD i.val) fun w => by
        rw [h w, hN w, hm₀ w, boolBin_false, boolBin_false]
        exact (by decide : ∀ a o d : Bool, (a && (o && d)) = (d && (a && o))) _ _ _
    · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true {P, m₀} i Finset.card_le_two
        (highPair_ge hP5 hm₀5)
      have h1 := h w
      rw [hN w, hm₀ w, boolBin_false, boolBin_true, hw P (Finset.mem_insert_self P _),
        hw m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)), hi, Bool.xor_self,
        Bool.and_false] at h1
      exact Bool.noConfusion h1
    · exact finLin (LinTerm.seedZero₂ hP5 hm₀5 hPQ hm₀Q fun w h1 h2 => by
          have hw := h w
          rw [boolBin_true, hN w, boolBin_false, hm₀ w, h1, h2, Bool.and_false,
            Bool.xor_false] at hw
          exact hw.symm)
        (hNlin (.seed m₀ hm₀5 hm₀Q hm₀))
    · exact finSeed2 m₀ i hm₀5 hm₀Q
        (.self fun w => by
          rw [h w, hN w, boolBin_true, boolBin_true, hm₀ w]
          exact (by decide : ∀ a o d : Bool, a = ((a ^^ (o ^^ d)) ^^ d ^^ o)) _ _ _)
        (.seed1XorObs m₀ hm₀5 hm₀Q fun w => by rw [hN w, boolBin_true, hm₀ w, Bool.xor_comm])
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact linTerm_ne_highBit hobs hP5 (hu.atomP.bin_linTerm hv.atomP isX₁) hPeq
  · exact hαB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hNB hu fun w => by rw [hPeq w, hv w, boolBin_comm]
  · exact hαB hv fun w => by rw [hPeq w, hu w]
  · exact hαα fun w => by rw [hPeq w, hu w, hv w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w]
  · exact hNB hv fun w => by rw [hPeq w, hu w]
  · exact hαN fun w => by rw [hPeq w, hu w, hv w, boolBin_comm]
  · exact hNN fun w => by rw [hPeq w, hu w, hv w]

/-- If the digits in `J` are all `1` and `rs.prod ≤ 2 ^ (J.card + 1)`, then two further digits are
not both `1`. Otherwise `J.card + 2` digits would be `1`, which needs a product of at least
`2 ^ (J.card + 2)`. -/
lemma digitBits_forbid_pair_of_card (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (J.card + 1)) {α β : Fin (digitWidth rs)} (hα : α ∉ J) (hβ : β ∉ J)
    (hαβ : α ≠ β) (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true) :
    ¬ (digitBits rs g α = true ∧ digitBits rs g β = true) := by
  intro ⟨h1, h2⟩
  let S : Finset (Fin (digitWidth rs)) := insert α (insert β J)
  have hScard : S.card = J.card + 2 := by
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hαβ, hα⟩),
      Finset.card_insert_of_notMem hβ]
  have hSall : ∀ j ∈ S, digitBits rs g j = true := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h1
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h2
    · exact hg j hj
  have hge := (digitBits_allTrue_bound rs S g hSall).1
  rw [hScard] at hge
  have h2 : 2 ^ (J.card + 2) = 2 * 2 ^ (J.card + 1) := by ring
  have hpos : 0 < 2 ^ (J.card + 1) := Nat.two_pow_pos _
  omega

/-- If the digits in `J` are all `1`, `rs.prod ≤ 2 ^ (J.card + 1)`, and there are more than
`J.card + 1` digits, then every further digit is `0`. If one of them were `1`, the `J.card + 1`
true digits would not be all the digits, and then the product must exceed `2 ^ (J.card + 1)`. -/
lemma digitBits_forbid_one_of_card (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (J.card + 1)) (hW : J.card + 1 < digitWidth rs)
    {α : Fin (digitWidth rs)} (hα : α ∉ J) (g : Fin rs.prod)
    (hg : ∀ j ∈ J, digitBits rs g j = true) : digitBits rs g α = false := by
  cases h1 : digitBits rs g α
  · rfl
  exfalso
  have hSall : ∀ j ∈ insert α J, digitBits rs g j = true := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h1
    · exact hg j hj
  have hgt := (digitBits_allTrue_bound rs _ g hSall).2
    (by rw [Finset.card_insert_of_notMem hα]; exact hW)
  rw [Finset.card_insert_of_notMem hα] at hgt
  omega

/-- The guess width exceeds `58`, so every missing digit (class `D`) is `0` on seeds whose high bits
are all `1`. A gate `w[T] = x ∘ y` over atoms, missing digits, and `N = obs[i] ∘ δ` (where `δ` is a
missing digit or a seed bit) must be `d ⊕ w[m]` for a missing digit `d` and a seed bit `m`.
* There is an all-high-ones seed where `N` and all missing digits vanish, so an AND with such an
  input fails there, and so does a gate over two of them.
* A gate over two atoms is a `LinTerm`.
* A missing digit XOR an observation bit fails on a seed with all high bits `1` and that
  observation bit `0`. A missing digit XOR a seed bit is the claimed form.
* `N ⊕ b` for an atom `b` fails. With `δ = w[m₀]` it is a `LinTerm`. With `N = obs[i] ∧ δ` an
  observation fact rules it out. With `N = obs[i] ⊕ δ`, a seed with all high bits `1` and suitable
  observation bits rules it out. -/
lemma wideGate_eq_digit_xor_seed {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {T E i : Fin 64} (hT5 : 5 ≤ T.val) (D : (u64 → Bool) → Prop)
    (hD : ∀ d, D d → ∀ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → d w = false)
    (isX₀ isX : Bool) {δ N x y : u64 → Bool}
    (hδ : D δ ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧ m₀ ≠ T ∧ ∀ w, δ w = w.getLsbD m₀.val)
    (hN : ∀ w, N w = boolBin isX₀ ((obs w).getLsbD i.val) (δ w))
    (hx : BaseAtom obs T E x ∨ D x ∨ ∀ w, x w = N w)
    (hy : BaseAtom obs T E y ∨ D y ∨ ∀ w, y w = N w)
    (heq : ∀ w, w.getLsbD T.val = boolBin isX (x w) (y w)) :
    ∃ d : u64 → Bool, ∃ m : Fin 64, D d ∧ 5 ≤ m.val ∧ m ≠ T ∧ m ≠ E ∧
      ∀ w, w.getLsbD T.val = (d w ^^ w.getLsbD m.val) := by
  have hxor_cancel : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  -- A seed with all high bits `1` on which `N` vanishes.
  obtain ⟨w₀, hall₀, hN₀⟩ : ∃ w₀ : u64, (∀ p : Fin 64, 5 ≤ p.val → w₀.getLsbD p.val = true) ∧
      N w₀ = false := by
    rcases hδ with hδ | ⟨m₀, hm₀5, _, hm₀⟩
    · obtain ⟨w, hall, hi, _⟩ := hobs.highAll_one_obs_zero_zero i i
      exact ⟨w, hall, by rw [hN w, hi, hD δ hδ w hall]; cases isX₀ <;> rfl⟩
    · cases isX₀
      · obtain ⟨w, hall, hi, _⟩ := hobs.highAll_one_obs_zero_zero i i
        exact ⟨w, hall, by rw [hN w, hi, boolBin_false, Bool.false_and]⟩
      · obtain ⟨w, hall, hi⟩ := hobs.highAll_one_obs_true i
        exact ⟨w, hall, by rw [hN w, hi, hm₀ w, hall m₀ hm₀5, boolBin_true, Bool.xor_self]⟩
  have hsmall0 : ∀ {z : u64 → Bool}, (D z ∨ ∀ w, z w = N w) → z w₀ = false := by
    intro z hz
    rcases hz with hz | hz
    · exact hD z hz w₀ hall₀
    · rw [hz w₀, hN₀]
  have hT₀ : w₀.getLsbD T.val = true := hall₀ T hT5
  -- The core case: a missing digit or `N` on the left, an atom on the right.
  have hmixed : ∀ {z b : u64 → Bool}, (D z ∨ ∀ w, z w = N w) → BaseAtom obs T E b →
      (∀ w, w.getLsbD T.val = boolBin isX (z w) (b w)) →
      ∃ d : u64 → Bool, ∃ m : Fin 64, D d ∧ 5 ≤ m.val ∧ m ≠ T ∧ m ≠ E ∧
        ∀ w, w.getLsbD T.val = (d w ^^ w.getLsbD m.val) := by
    intro z b hz hb h
    cases isX
    · have hw := h w₀
      rw [boolBin_false, hsmall0 hz, Bool.false_and, hT₀] at hw
      exact Bool.noConfusion hw
    rcases hz with hz | hz
    · cases hb with
      | obsBit s hs =>
        obtain ⟨w, hall, hs0, _⟩ := hobs.highAll_one_obs_zero_zero s s
        have hw := h w
        rw [boolBin_true, hD z hz w hall, hs w, hs0, hall T hT5] at hw
        exact Bool.noConfusion hw
      | seed m hm5 hmT hmE hm =>
        exact ⟨z, m, hz, hm5, hmT, hmE, fun w => by rw [h w, boolBin_true, hm w]⟩
    exfalso
    rcases hδ with hδ | ⟨m₀, hm₀5, hm₀T, hm₀⟩
    swap
    · exact linTerm_bin_ne_highBit hobs hT5 true
        (pred_of_pointwise (pred_of_pointwise
          ((SeedObsAtom.obsBit i fun _ => rfl).bin_linTerm (.seed m₀ hm₀5 hm₀T hm₀) isX₀) hN) hz)
        hb.atomP.linTerm h
    cases isX₀
    · cases hb with
      | obsBit s hs =>
        exact obs_xor_and_ne_highBit hobs false s i T hT5 δ fun w => by
          rw [h w, boolBin_true, hz w, hN w, boolBin_false, hs w]
          exact (by decide : ∀ x y : Bool, ((x ^^ false) ^^ y) = (y ^^ x)) _ _
      | seed m hm5 hmT _ hm =>
        exact obs_and_ne_xor_highBits hobs i T m hmT.symm hT5 hm5 δ fun w => by
          rw [h w, boolBin_true, hz w, hN w, boolBin_false, hm w]; exact hxor_cancel _ _
    · cases hb with
      | obsBit s hs =>
        obtain ⟨w, hall, hi0, hs0⟩ := hobs.highAll_one_obs_zero_zero i s
        have hw := h w
        rw [boolBin_true, hz w, hN w, boolBin_true, hi0, hD δ hδ w hall, hs w, hs0,
          hall T hT5] at hw
        exact Bool.noConfusion hw
      | seed m hm5 _ _ hm =>
        obtain ⟨w, hall, hi1⟩ := hobs.highAll_one_obs_true i
        have hw := h w
        rw [boolBin_true, hz w, hN w, boolBin_true, hi1, hD δ hδ w hall, hm w, hall m hm5,
          hall T hT5] at hw
        exact Bool.noConfusion hw
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (linTerm_ne_highBit hobs hT5 (hx.atomP.bin_linTerm hy.atomP isX) heq).elim
  · exact hmixed hy hx fun w => by rw [heq w, boolBin_comm]
  · exact hmixed hx hy heq
  · have hw := heq w₀
    rw [hsmall0 hx, hsmall0 hy, hT₀] at hw
    cases isX <;> exact Bool.noConfusion hw

/-- Bits of the all-ones seed with two bits `a ≠ b` cleared. -/
lemma allOnesXorTwoPow₂_getLsbD {a b : Fin 64} (hab : a ≠ b) (x : Fin 64) :
    (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val).getLsbD x.val =
      decide (x ≠ a ∧ x ≠ b) := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, x.isLt, decide_true, twoPow_getLsbD,
    Bool.true_xor]
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

/-- Both output bits are a missing digit XOR a seed bit: `w[P] = d ⊕ w[m]` and
`w[Q] = d' ⊕ w[m']`. The same digit cannot appear in both, since only `w[Q]` changes on the seed
`2^Q`. Two different digits cannot both be `1` once every other seed bit is `1`, yet a seed that
clears `P` (and also `Q` unless `m' = P`) makes both of them `1`. -/
lemma digitXorSeed_pair_impossible {d d' : u64 → Bool} {P Q m m' : Fin 64} (hPQ : P ≠ Q)
    (hmP : m ≠ P) (hmQ : m ≠ Q) (hm'Q : m' ≠ Q)
    (hP : ∀ w, w.getLsbD P.val = (d w ^^ w.getLsbD m.val))
    (hQ : ∀ w, w.getLsbD Q.val = (d' w ^^ w.getLsbD m'.val))
    (hpair : (∀ w, d w = d' w) ∨ ∀ w : u64, (∀ x : Fin 64, x ≠ P → x ≠ Q → w.getLsbD x.val = true) →
      ¬ (d w = true ∧ d' w = true)) : False := by
  rcases hpair with hsame | hforbid
  · have h1 := hP (BitVec.twoPow 64 Q.val)
    have h2 := hQ (BitVec.twoPow 64 Q.val)
    rw [twoPow_getLsbD, twoPow_getLsbD, decide_eq_false hPQ, decide_eq_false hmQ,
      Bool.xor_false] at h1
    rw [twoPow_getLsbD, twoPow_getLsbD, decide_eq_true rfl, decide_eq_false hm'Q,
      Bool.xor_false, ← hsame] at h2
    exact Bool.noConfusion (h1.trans h2.symm)
  by_cases hm'P : m' = P
  · subst hm'P
    let w := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 m'.val
    have hw : ∀ x : Fin 64, w.getLsbD x.val = decide (x ≠ m') := allOnesXorTwoPow_getLsbD m'
    refine hforbid w (fun x hxP _ => by rw [hw x, decide_eq_true hxP]) ⟨?_, ?_⟩
    · have h1 := hP w
      rw [hw m', hw m, decide_eq_false (not_not.mpr rfl), decide_eq_true hmP] at h1
      exact (by decide : ∀ x : Bool, false = (x ^^ true) → x = true) _ h1
    · have h2 := hQ w
      rw [hw Q, hw m', decide_eq_true hPQ.symm, decide_eq_false (not_not.mpr rfl)] at h2
      exact (by decide : ∀ x : Bool, true = (x ^^ false) → x = true) _ h2
  · let w := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 P.val ^^^ BitVec.twoPow 64 Q.val
    have hw : ∀ x : Fin 64, w.getLsbD x.val = decide (x ≠ P ∧ x ≠ Q) :=
      allOnesXorTwoPow₂_getLsbD hPQ
    refine hforbid w (fun x hxP hxQ => by rw [hw x, decide_eq_true ⟨hxP, hxQ⟩]) ⟨?_, ?_⟩
    · have h1 := hP w
      rw [hw P, hw m, decide_eq_false (fun h => h.1 rfl), decide_eq_true ⟨hmP, hmQ⟩] at h1
      exact (by decide : ∀ x : Bool, false = (x ^^ true) → x = true) _ h1
    · have h2 := hQ w
      rw [hw Q, hw m', decide_eq_false (fun h => h.2 rfl), decide_eq_true ⟨hm'P, hm'Q⟩] at h2
      exact (by decide : ∀ x : Bool, false = (x ^^ true) → x = true) _ h2

/-- A guess digit that the circuit never copies to an output: `w ↦ digit j` for some `j ∉ J`. -/
def missingDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ j ∉ guessInIndices I.c, ∀ w, d w = I.digit w j

/-- With at most `J.card + 1` digits there is at most one missing digit, so all missing digits are
one function `α` (constant `false` if there is none). -/
lemma missingDigit_unique (I : InvCircuit) (hW : digitWidth I.rs ≤ (guessInIndices I.c).card + 1) :
    ∃ α : u64 → Bool, ∀ d, missingDigit I d → ∀ w, d w = α w := by
  by_cases hex : ∃ j, j ∉ guessInIndices I.c
  · obtain ⟨α₀, hα₀⟩ := hex
    refine ⟨fun w => I.digit w α₀, fun d ⟨j, hj, hd⟩ w => ?_⟩
    have hjα : j = α₀ := Finset.card_le_one.mp
      (by rw [Finset.card_compl, Fintype.card_fin]; omega) j (Finset.mem_compl.mpr hj) α₀
      (Finset.mem_compl.mpr hα₀)
    rw [hd w, hjα]
  · push Not at hex
    exact ⟨fun _ => false, fun d ⟨j, hj, _⟩ => absurd (hex j) hj⟩

/-- With more than `J.card + 1` digits, a missing digit is `0` whenever all digits in `J` are `1`
(`digitBits_forbid_one_of_card`). -/
lemma missingDigit_eq_false (I : InvCircuit)
    (hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1))
    (hW : (guessInIndices I.c).card + 1 < digitWidth I.rs) {d : u64 → Bool}
    (hd : missingDigit I d) (w : u64) (hw : ∀ j ∈ guessInIndices I.c, I.digit w j = true) :
    d w = false := by
  obtain ⟨j, hj, hdj⟩ := hd
  rw [hdj w]
  exact digitBits_forbid_one_of_card I.rs _ hle hW hj (I.guess w) hw

/-- Two missing digits are the same digit, or they are never both `1` while all digits in `J` are
`1` (`digitBits_forbid_pair_of_card`). -/
lemma missingDigit_pair (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1))
    {d d' : u64 → Bool} (hd : missingDigit I d) (hd' : missingDigit I d') :
    (∀ w, d w = d' w) ∨ ∀ w : u64, (∀ j ∈ guessInIndices I.c, I.digit w j = true) →
      ¬ (d w = true ∧ d' w = true) := by
  obtain ⟨j, hj, hdj⟩ := hd
  obtain ⟨j', hj', hdj'⟩ := hd'
  by_cases hjj : j = j'
  · subst hjj
    exact Or.inl fun w => (hdj w).trans (hdj' w).symm
  · refine Or.inr fun w hw ⟨h1, h2⟩ => ?_
    rw [hdj w] at h1
    rw [hdj' w] at h2
    exact digitBits_forbid_pair_of_card I.rs _ hle hj hj' hjj (I.guess w) hw ⟨h1, h2⟩

/-- An atom away from `P` and `Q` is in particular an atom away from `Q`. -/
lemma BaseAtom.retarget {obs : u64 → u64} {P Q : Fin 64} {f : u64 → Bool}
    (hf : BaseAtom obs P Q f) : BaseAtom obs Q Q f := by
  cases hf with
  | obsBit s hs => exact .obsBit s hs
  | seed m hm5 _ hmQ hm => exact .seed m hm5 hmQ hmQ hm

/-- The OneSlack case with `O_o = 5` and no guess gate, once its two mix outputs `P, Q` are ordered
so that the gate `rP` of `P` comes before the gate `rQ` of `Q`. The circuit has at most one more gate.
The earliest mix gate reads an observation value `L` and a guess digit `δ`.
* If that gate is `rP`, `w[P] = L ⊕ δ` with `δ` a missing digit (`outputFirst_pin`). For guess width
  above `58` this fails on an all-high-ones seed. Otherwise `δ` is the unique missing digit, and the
  gate of `Q` fails (`outputFirst_narrow_impossible`).
* Otherwise it is the extra gate `N`. For guess width at most `58` this is
  `mixFirst_narrow_impossible`. Above `58`, both outputs are a missing digit XOR a seed bit
  (`wideGate_eq_digit_xor_seed`), which `digitXorSeed_pair_impossible` refutes. -/
lemma oneSlack_obs5_ordered_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo5 : (outputsOf I.c .obs).card = 5)
    (hGg0 : (gatesOf I.c .guess).card = 0) {P Q : Fin 64} {rP rQ : Fin I.c.size} (hPQ : P ≠ Q)
    (hoP : I.c.outputs P = .gate rP) (hoQ : I.c.outputs Q = .gate rQ)
    (hPmix : wireClass I.c (.gate rP) = .mix) (hQmix : wireClass I.c (.gate rQ) = .mix)
    (hrPQ : rP < rQ) : False := by
  have hobs := I.hobs
  have hinj := I.outputs_injective
  have hsize := I.hsize
  have hobsEq5 : outputsOf I.c .obs = lowBits 5 :=
    Finset.eq_of_subset_of_card_le h.obs_sub (by rw [hSo5, card_lowBits (n := 5) (by decide)])
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    fun k hk => not_lt.mp (by
      rw [← mem_lowBits, ← hobsEq5]
      intro h'; rw [mem_outputsOf.mp h'] at hk; cases hk)
  have hP5 : 5 ≤ P.val := hge5 P (by rw [hoP, hPmix])
  have hQ5 : 5 ≤ Q.val := hge5 Q (by rw [hoQ, hQmix])
  -- The guessed digits `J`: each is a high seed bit other than `P, Q`.
  have hJcard : (guessInIndices I.c).card = 57 := by
    rw [card_guessInIndices I.c hinj hGg0, hM57]
  have hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1) := by
    rw [hJcard, ← hM57]; exact h.prod_le
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ P ∧ m ≠ Q ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoP] at hmo; cases hmo),
      (fun h' => by rw [h', hoQ] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hJhigh : ∀ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) →
      ∀ j ∈ guessInIndices I.c, I.digit w j = true := fun w hall j hj => by
    obtain ⟨m, hm5, _, _, hm⟩ := hJw j hj
    rw [hm w, hall m hm5]
  -- Every wire is an atom, a missing digit, one of the two output gates, or the extra gate.
  have hwire : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      BaseAtom I.obs P Q (fun w => I.tr w u) ∨ missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
        u = .gate rP ∨ u = .gate rQ ∨ ∃ k, k ≠ rP ∧ k ≠ rQ ∧ u = .gate k := fun u => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl (.obsBit p fun w => I.tr_obs w p)
    · by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmP, hmQ, hm⟩ := hJw j hj
        exact Or.inl (.seed m hm5 hmP hmQ fun w => by rw [I.tr_guess, hm w])
      · exact Or.inr (Or.inl ⟨j, hj, fun w => I.tr_guess w j⟩)
    · by_cases hkP : k = rP
      · exact Or.inr (Or.inr (Or.inl (congrArg Wire.gate hkP)))
      by_cases hkQ : k = rQ
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Wire.gate hkQ))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hkP, hkQ, rfl⟩)))
  -- There is at most one gate besides `rP` and `rQ`.
  have hextra : ∀ k k' : Fin I.c.size, k ≠ rP → k ≠ rQ → k' ≠ rP → k' ≠ rQ → k = k' := by
    intro k k' hkP hkQ hk'P hk'Q
    by_contra hkk
    have hP3 : rP ∉ ({rQ, k, k'} : Finset (Fin I.c.size)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hrPQ.ne, Ne.symm hkP, Ne.symm hk'P⟩
    have hQ2 : rQ ∉ ({k, k'} : Finset (Fin I.c.size)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hkQ, Ne.symm hk'Q⟩
    have h4 : ({rP, rQ, k, k'} : Finset (Fin I.c.size)).card = 4 := by
      rw [Finset.card_insert_of_notMem hP3, Finset.card_insert_of_notMem hQ2,
        Finset.card_pair hkk]
    have := Finset.card_le_univ ({rP, rQ, k, k'} : Finset (Fin I.c.size))
    rw [h4, Fintype.card_fin] at this
    omega
  -- An observation gate other than `rP, rQ` combines two observation bits.
  have hobsGate : ∀ k : Fin I.c.size, wireClass I.c (.gate k) = .obs →
      ∃ (isX : Bool) (p q : Fin 64), ∀ w, I.tr w (.gate k) =
        boolBin isX ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) := by
    intro k hkobs
    have hkP : k ≠ rP := fun h' => by rw [h', hPmix] at hkobs; cases hkobs
    have hkQ : k ≠ rQ := fun h' => by rw [h', hQmix] at hkobs; cases hkobs
    obtain ⟨Gk⟩ := binGate_of_nonconst I.c k (by simp [hkobs])
    have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess Gk.wireClass_eq.symm).trans (by rw [hkobs]))
    have hleaf : ∀ v : Wire (64 + digitWidth I.rs) I.c.size, (∀ j, v = .gate j → j < k) →
        (wireClass I.c v).hasGuess = false → ∃ i : Fin 64, v = .input (Fin.castAdd _ i) :=
      fun v hvlt hv => (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
        have hjP : j ≠ rP := fun h' => by
          rw [h'] at hjG
          rcases Finset.mem_union.mp hjG with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hPmix <;>
            cases hPmix
        have hjQ : j ≠ rQ := fun h' => by
          rw [h'] at hjG
          rcases Finset.mem_union.mp hjG with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hQmix <;>
            cases hQmix
        exact lt_irrefl _ (hextra j k hjP hjQ hkP hkQ ▸ hvlt j hj)
    obtain ⟨i₁, hi₁⟩ := hleaf Gk.lhs Gk.lhs_lt hl
    obtain ⟨i₂, hi₂⟩ := hleaf Gk.rhs Gk.rhs_lt hr
    refine ⟨Gk.isXor, i₁, i₂, fun w => (Gk.trace_eq (I.env w)).trans ?_⟩
    rw [hi₁, hi₂]
    exact congrArg₂ (boolBin Gk.isXor) (I.tr_obs w i₁) (I.tr_obs w i₂)
  -- The two output gates.
  obtain ⟨GP⟩ := binGate_of_nonconst I.c rP (by simp [hPmix])
  obtain ⟨GQ⟩ := binGate_of_nonconst I.c rQ (by simp [hQmix])
  have hgP : ∀ w : u64, w.getLsbD P.val = boolBin GP.isXor (I.tr w GP.lhs) (I.tr w GP.rhs) :=
    fun w => (I.tr_gate_of_output hoP w).symm.trans (GP.trace_eq (I.env w))
  have hgQ : ∀ w : u64, w.getLsbD Q.val = boolBin GQ.isXor (I.tr w GQ.lhs) (I.tr w GQ.rhs) :=
    fun w => (I.tr_gate_of_output hoQ w).symm.trans (GQ.trace_eq (I.env w))
  -- The earliest mix gate `r₀ = L ∘ δ₀`.
  obtain ⟨r₀, hmin⟩ : ∃ r₀, IsLeast (↑(gatesOf I.c .mix) : Set (Fin I.c.size)) r₀ :=
    ⟨_, (gatesOf I.c .mix).isLeast_min' ⟨rP, mem_gatesOf.mpr hPmix⟩⟩
  have hr₀P : r₀ ≤ rP := hmin.2 (mem_gatesOf.mpr hPmix)
  obtain ⟨G₀, hG₀l, hG₀r⟩ := earliestMixGate_inputs I.c hmin
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, G₀.rhs = .input (Fin.natAdd 64 j₀) := by
    rcases wire_cases G₀.rhs with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [hp, wireClass_castAdd] at hG₀r; simp at hG₀r
    · exact ⟨j, hj⟩
    · exact absurd (Finset.card_eq_zero.mp hGg0 ▸ mem_gatesOf.mpr (hk ▸ hG₀r))
        (Finset.notMem_empty k)
  have hg₀ : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀) :=
    fun w => (G₀.trace_eq (I.env w)).trans (by rw [hj₀]; exact congrArg _ (I.tr_guess w j₀))
  have hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ P ∧ m₀ ≠ Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val := by
    by_cases hj : j₀ ∈ guessInIndices I.c
    · exact Or.inr (hJw j₀ hj)
    · exact Or.inl ⟨j₀, hj, fun _ => rfl⟩
  by_cases hr₀ : r₀ = rP
  · /- Case (i): the earliest mix gate is the output gate of `P`. Its observation input `L` is an
    observation bit or an observation gate. -/
    subst hr₀
    obtain ⟨isXL, p, q, hLe, hLX⟩ : ∃ (isXL : Bool) (p q : Fin 64),
        (∀ w, I.tr w G₀.lhs = boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) ∧
        ((p = q ∧ isXL = false) ∨ ∃ k, k ≠ r₀ ∧ k ≠ rQ ∧ G₀.lhs = .gate k) := by
      rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
      · exact ⟨false, p, p, fun w => by rw [hp, I.tr_obs, boolBin_false, Bool.and_self],
          Or.inl ⟨rfl, rfl⟩⟩
      · have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
        obtain ⟨isX, p, q, hpq⟩ := hobsGate k hkobs
        exact ⟨isX, p, q, fun w => by rw [hk, hpq w],
          Or.inr ⟨k, (fun h' => by rw [h', hPmix] at hkobs; cases hkobs),
            (fun h' => by rw [h', hQmix] at hkobs; cases hkobs), hk⟩⟩
    have hP0 : ∀ w : u64, w.getLsbD P.val = boolBin G₀.isXor
        (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) (I.digit w j₀) :=
      fun w => by rw [← I.tr_gate_of_output hoP w, hg₀ w, hLe w]
    obtain ⟨hX0, hD0⟩ := outputFirst_pin hobs hP5 isXL G₀.isXor (missingDigit I.toInvCircuit)
      (hδ₀.imp_right fun ⟨m, hm5, hmP, _, hm⟩ => ⟨m, hm5, hmP, hm⟩) hP0
    by_cases hW : digitWidth I.rs ≤ 58
    swap
    · -- Guess width above `58`: the missing digit `δ₀` vanishes on all-high-ones seeds.
      obtain ⟨w, hall, hp0, hq0⟩ := hobs.highAll_one_obs_zero_zero p q
      have hw := hP0 w
      rw [hX0, hp0, hq0, missingDigit_eq_false I.toInvCircuit hle (by omega) hD0 w (hJhigh w hall),
        hall P hP5] at hw
      revert hw; cases isXL <;> decide
    obtain ⟨α, hα⟩ := missingDigit_unique I.toInvCircuit (by omega)
    have hPeq : ∀ w : u64, w.getLsbD P.val =
        (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) ^^ α w) := fun w => by
      rw [hP0 w, hX0, boolBin_true, hα _ hD0 w]
    -- Inputs of the gate of `Q`: atoms, `α`, `w[P]`, or the extra gate.
    have hinQ : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
          (∀ w, I.tr w u = w.getLsbD P.val) ∨ ∃ k, k ≠ r₀ ∧ k ≠ rQ ∧ k < rQ ∧ u = .gate k := by
      intro u hult
      rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl (hα _ hu))
      · exact Or.inr (Or.inr (Or.inl (I.tr_gate_of_output hoP)))
      · exact absurd (hult rQ rfl) (lt_irrefl _)
      · exact Or.inr (Or.inr (Or.inr ⟨k, hkP, hkQ, hult k rfl, rfl⟩))
    by_cases hex : ∃ k, k ≠ r₀ ∧ k ≠ rQ ∧ k < rQ
    swap
    · -- No extra gate below `rQ`.
      have hin' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
          BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
            (∀ w, I.tr w u = w.getLsbD P.val) ∨ ∀ w, I.tr w u =
              boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) := by
        intro u hult
        rcases hinQ u hult with hu | hu | hu | ⟨k, hkP, hkQ, hklt, _⟩
        · exact Or.inl hu
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr (Or.inl hu))
        · exact absurd ⟨k, hkP, hkQ, hklt⟩ hex
      exact outputFirst_narrow_impossible hobs hP5 hQ5 hPQ isXL GQ.isXor hPeq
        (Or.inl fun _ => rfl) (hin' _ GQ.lhs_lt) (hin' _ GQ.rhs_lt) hgQ
    -- The extra gate `kX` below `rQ`: it is `L` itself, or (when `L` is an observation bit) a
    -- constant, an observation gate, or a mix gate over atoms, `α`, and `w[P]`.
    obtain ⟨kX, hkXP, hkXQ, hkXlt⟩ := hex
    have hin' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
          (∀ w, I.tr w u = w.getLsbD P.val) ∨ ∀ w, I.tr w u = I.tr w (.gate kX) := by
      intro u hult
      rcases hinQ u hult with hu | hu | hu | ⟨k, hkP, hkQ, _, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl hu))
      · exact Or.inr (Or.inr (Or.inr fun w => by rw [hextra k kX hkP hkQ hkXP hkXQ]))
    refine outputFirst_narrow_impossible hobs hP5 hQ5 hPQ isXL GQ.isXor hPeq ?_
      (hin' _ GQ.lhs_lt) (hin' _ GQ.rhs_lt) hgQ
    rcases hLX with ⟨rfl, rfl⟩ | ⟨k, hkP, hkQ, hk⟩
    swap
    · exact Or.inl fun w => by rw [← hLe w, hk, hextra k kX hkP hkQ hkXP hkXQ]
    refine Or.inr ⟨rfl, rfl, ?_⟩
    cases hc : wireClass I.c (.gate kX) with
    | mk ho hg =>
      cases ho <;> cases hg
      · exact Or.inl (.const (I.tr 0#64 (.gate kX)) fun w =>
          trace_const_of_empty_support I.c _ hc (I.env w) (I.env 0#64))
      · exact absurd (Finset.card_eq_zero.mp hGg0 ▸ mem_gatesOf.mpr hc) (Finset.notMem_empty kX)
      · obtain ⟨isX, p', q', hpq⟩ := hobsGate kX hc
        exact Or.inl (pred_of_pointwise
          ((SeedObsAtom.obsBit (Q := Q) (f := fun w => (I.obs w).getLsbD p'.val) p' fun _ => rfl).bin_linTerm
            (.obsBit q' fun _ => rfl) isX) hpq)
      · have hkXgt : r₀ < kX := lt_of_le_of_ne (hmin.2 (mem_gatesOf.mpr hc)) (Ne.symm hkXP)
        obtain ⟨GN⟩ := binGate_of_nonconst I.c kX (by rw [hc]; intro h'; cases h')
        have hinN : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < kX) →
            BaseAtom I.obs P Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
              ∀ w, I.tr w u = w.getLsbD P.val := by
          intro u hult
          rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
          · exact Or.inl hu
          · exact Or.inr (Or.inl (hα _ hu))
          · exact Or.inr (Or.inr (I.tr_gate_of_output hoP))
          · exact absurd (lt_trans (hult rQ rfl) hkXlt) (lt_irrefl _)
          · exact absurd (hextra k kX hkP hkQ hkXP hkXQ ▸ hult k rfl) (lt_irrefl _)
        exact Or.inr ⟨GN.isXor, _, _, hinN _ GN.lhs_lt, hinN _ GN.rhs_lt,
          fun w => GN.trace_eq (I.env w)⟩
  · /- Case (ii): the earliest mix gate is the extra gate `N = obs[i] ∘ δ₀`, below `rP`. -/
    have hr₀lt : r₀ < rP := lt_of_le_of_ne hr₀P hr₀
    have hr₀Q : r₀ ≠ rQ := (lt_trans hr₀lt hrPQ).ne
    have hone : ∀ k, k ≠ rP → k ≠ rQ → k = r₀ := fun k hkP hkQ => hextra k r₀ hkP hkQ hr₀ hr₀Q
    obtain ⟨i, hi⟩ : ∃ i : Fin 64, G₀.lhs = .input (Fin.castAdd _ i) := by
      rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
      · exact ⟨p, hp⟩
      · exfalso
        have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
        have hk0 : k = r₀ := hone k (fun h' => by rw [h', hPmix] at hkobs; cases hkobs)
          (fun h' => by rw [h', hQmix] at hkobs; cases hkobs)
        exact lt_irrefl _ (hk0 ▸ G₀.lhs_lt k hk)
    have hN : ∀ w, I.tr w (.gate r₀) =
        boolBin G₀.isXor ((I.obs w).getLsbD i.val) (I.digit w j₀) := fun w => by
      rw [hg₀ w, hi, I.tr_obs]
    have hinP : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rP) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
          ∀ w, I.tr w u = I.tr w (.gate r₀) := by
      intro u hult
      rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact absurd (hult rP rfl) (lt_irrefl _)
      · exact absurd (lt_trans (hult rQ rfl) hrPQ) (lt_irrefl _)
      · exact Or.inr (Or.inr fun w => by rw [hone k hkP hkQ])
    have hinQ : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
        BaseAtom I.obs P Q (fun w => I.tr w u) ∨ missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
          (∀ w, I.tr w u = I.tr w (.gate r₀)) ∨ ∀ w, I.tr w u = w.getLsbD P.val := by
      intro u hult
      rcases hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inr (I.tr_gate_of_output hoP)))
      · exact absurd (hult rQ rfl) (lt_irrefl _)
      · exact Or.inr (Or.inr (Or.inl fun w => by rw [hone k hkP hkQ]))
    by_cases hW : digitWidth I.rs ≤ 58
    · obtain ⟨α, hα⟩ := missingDigit_unique I.toInvCircuit (by omega)
      exact mixFirst_narrow_impossible hobs hP5 hQ5 hPQ G₀.isXor GP.isXor GQ.isXor
        (hδ₀.imp_left (hα _)) hN
        ((hinP _ GP.lhs_lt).imp_right (Or.imp_left (hα _)))
        ((hinP _ GP.rhs_lt).imp_right (Or.imp_left (hα _))) hgP
        ((hinQ _ GQ.lhs_lt).imp_right (Or.imp_left (hα _)))
        ((hinQ _ GQ.rhs_lt).imp_right (Or.imp_left (hα _))) hgQ
    · have hD : ∀ d, missingDigit I.toInvCircuit d → ∀ w : u64,
          (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = true) → d w = false :=
        fun d hd w hall => missingDigit_eq_false I.toInvCircuit hle (by omega) hd w (hJhigh w hall)
      obtain ⟨d, m, hd, -, hmP, hmQ, hPd⟩ := wideGate_eq_digit_xor_seed hobs hP5 (E := Q) _ hD
        G₀.isXor GP.isXor (hδ₀.imp_right fun ⟨m₀, h5, hP, _, h⟩ => ⟨m₀, h5, hP, h⟩) hN
        (hinP _ GP.lhs_lt) (hinP _ GP.rhs_lt) hgP
      -- For the gate of `Q`, the atoms and `w[P]` are atoms away from `Q`.
      have hretQ : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < rQ) →
          BaseAtom I.obs Q Q (fun w => I.tr w u) ∨
            missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
            ∀ w, I.tr w u = I.tr w (.gate r₀) := fun u hult => by
        rcases hinQ u hult with hu | hu | hu | hu
        · exact Or.inl hu.retarget
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr hu)
        · exact Or.inl (pred_of_pointwise (BaseAtom.seed P hP5 hPQ hPQ fun _ => rfl) hu)
      obtain ⟨d', m', hd', -, hm'Q, -, hQd⟩ := wideGate_eq_digit_xor_seed hobs hQ5 (E := Q) _ hD
        G₀.isXor GQ.isXor (hδ₀.imp_right fun ⟨m₀, h5, _, hQ, h⟩ => ⟨m₀, h5, hQ, h⟩) hN
        (hretQ _ GQ.lhs_lt) (hretQ _ GQ.rhs_lt) hgQ
      refine digitXorSeed_pair_impossible hPQ hmP hmQ hm'Q hPd hQd
        ((missingDigit_pair I.toInvCircuit hle hd hd').imp_right fun hF w hw =>
          hF w fun j hj => ?_)
      obtain ⟨m'', _, hm''P, hm''Q, hm''⟩ := hJw j hj
      rw [hm'' w, hw m'' hm''P hm''Q]

/-- The OneSlack case with `O_o = 5` and no guess gate. The two mix outputs are gates. Order them by
gate index and apply `oneSlack_obs5_ordered_impossible`. -/
lemma oneSlack_obs5_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo5 : (outputsOf I.c .obs).card = 5)
    (hGg0 : (gatesOf I.c .guess).card = 0) : False := by
  have hcount := h.obs_add_mix
  obtain ⟨P, Q, hPQ, hPQeq⟩ := Finset.card_eq_two.mp (by omega : (outputsOf I.c .mix).card = 2)
  obtain ⟨rP, hrP, hoP⟩ := S_mix_output_is_gate I.c P
    (by rw [hPQeq]; exact Finset.mem_insert_self P _)
  obtain ⟨rQ, hrQ, hoQ⟩ := S_mix_output_is_gate I.c Q
    (by rw [hPQeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Q))
  have hr : rP ≠ rQ := fun h' => hPQ (I.outputs_injective (by rw [hoP, hoQ, h']))
  rcases lt_or_gt_of_ne hr with hlt | hlt
  · exact oneSlack_obs5_ordered_impossible I h hM57 hSo5 hGg0 hPQ hoP hoQ
      (mem_gatesOf.mp hrP) (mem_gatesOf.mp hrQ) hlt
  · exact oneSlack_obs5_ordered_impossible I h hM57 hSo5 hGg0 hPQ.symm hoQ hoP
      (mem_gatesOf.mp hrQ) (mem_gatesOf.mp hrP) hlt

/-- `OneSlack` subcase `O_o = 5`, `G_g = 0` (`O_m = 2`). -/
lemma oneSlack_impossible (I : EvenParityInv) (h : OneSlack I.toInvCircuit) : False := by
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum : (outputsOf I.c .obs).card + (outputsOf I.c .guess).card +
      (outputsOf I.c .mix).card = 64 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0 : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0 ⊢; omega
  have hcount := h.obs_add_mix
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hG := gate_classes_card I.c
  have hM57 : (outputsOf I.c .guess).card = 57 := by omega
  by_cases hSo4 : (outputsOf I.c .obs).card = 4
  · exact oneSlack_obs4_impossible I h hM57 hSo4
  · by_cases hGg1 : (gatesOf I.c .guess).card = 1
    · exact oneSlack_guessGate_impossible I h hM57 hGg1
    · exact oneSlack_obs5_impossible I h hM57 (by omega) (by omega)

/-- No decoder with at most three gates inverts an observation map with `EvenParityObsProps`
using at most `2 ^ 58` guesses: every circuit falls into one of the three slack cases, and each is
impossible. -/
theorem evenParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : EvenParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  let I : EvenParityInv := {
    obs := obs
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w
    hobs := hobs
    hsize := hsize
    hle := hrs ▸ hNle
  }
  rcases classify_circuit I with h | h | h
  · exact covered_impossible I h
  · exact oneSlack_impossible I h
  · exact twoSlack_impossible I h

public theorem example_1_1 : ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
  evenParity_3_2pow58_impossible (decorationObs 1 1) decorationSeed11_empirical_props
