import Minecraft.Slop

-- s1 statement elaborates
#check ∀ {σ : Cslib.Circuits.Signature} {n g : ℕ}
    (p : Cslib.Circuits.Program σ n g) (r : Fin g),
    (∀ (U : Type) (I : Cslib.Circuits.Interpretation σ U) (x : Fin n → U),
      p.trace I x (Cslib.Circuits.Wire.gate r) =
        I (p.lines r).op (fun a => p.trace I x ((p.lines r).wires a))) ∧
    p.wireSupport (Cslib.Circuits.Wire.gate r) =
      Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) ∧
    (∀ a (j : Fin g), (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r)

-- s2
#check ∀ (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c),
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod

-- s3
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (i : Fin (64 + digitWidth rs))
    (hk : c.outputs k = Cslib.Circuits.Wire.input i) (hi : i.val < 64), k.val < 4

-- s4
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1),
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r

-- E1, E2, E3
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs)
    (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val),
    k.val = 4 ∧ b = true
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs) (f : u64 → Bool)
    (i k : Fin 64) (hk : 4 ≤ k.val)
    (himp : ∀ w : u64, f w = true → (obs w).getLsbD i.val = true)
    (h : ∀ w : u64, f w = w.getLsbD k.val), False
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs) (i j l k : Fin 64)
    (hk : 4 ≤ k.val)
    (h : ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val)
      = w.getLsbD k.val), False

-- s5
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 5 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r)
    (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate j →
      c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b),
    False

-- s6
#check ∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Cslib.Circuits.Wire.input i →
      i.val < 64 → k.val < 4),
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
    (S_mix c).card ≤ (G_mix c).card ∧
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card ∧
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card ∧
    (∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size

-- s7
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4)
    (h3 : 3 ≤ (G_const c).card + (G_obs c).card),
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1
