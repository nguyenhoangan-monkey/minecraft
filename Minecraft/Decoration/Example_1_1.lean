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
    fun S i j _ hS => ?_, fun b k i j hk => ?_, fun c k l i hk => ?_,
    checkNeObsEq_sound heq hneObsEq,
    checkXorZero_sound heq hxorZero,
    fun S l i _ hS hli => ?_,
    checkNeTable_sound hneEq hneTbl,
    fun i j => ?_, fun k i₀ i₁ i₂ c hk => ?_, fun k i₀ i₁ i₂ i₃ c hk => ?_,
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
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).1
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    refine ⟨seed64 r, ?_, fun p hpS => ?_, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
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
