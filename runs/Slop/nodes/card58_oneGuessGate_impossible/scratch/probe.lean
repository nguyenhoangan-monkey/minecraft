import Minecraft.Slop

-- s2 card58_wire_values (statement elaborated as a Prop)
#check (∀ (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
    (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w),
    (∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (gw w)) (c.outputs k) = w.getLsbD k.val) ∧
    (∀ (w : u64) (i : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val) ∧
    (∀ (w : u64) (j : Fin (digitWidth rs)),
      c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        (Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) = digitBits rs (gw w) j))

-- s3 guess_inputs_cover
#check (∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
    (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)),
    (T.card = D → ∀ j : Fin D, ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j)) ∧
    (T.card + 1 = D → ∃ j₀ : Fin D, ∀ j : Fin D, j ≠ j₀ →
        ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j)))

-- s4 card58_guessGate_inputs
#check (∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64) (γ : Fin c.size)
    (hγ : γ ∈ G_guess c)
    (hbelow : ∀ r : Fin c.size, r < γ → wireUsesObs c (Cslib.Circuits.Wire.gate r)),
    ∃ (isXor : Bool) (p q : Fin D), ∀ x : Fin (64 + D) → Bool,
      c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate γ) =
        (if isXor then (x (Fin.natAdd 64 p) ^^ x (Fin.natAdd 64 q))
         else (x (Fin.natAdd 64 p) && x (Fin.natAdd 64 q))))

-- s5 card58_guessGate_bool
#check (∀ {D : ℕ} (U : u64 → Fin D → Bool) (S : Finset (Fin 64))
    (k₀ : Fin 64) (hk₀ : k₀ ∈ S) (j₀ : Fin D)
    (hcov : ∀ j : Fin D, j ≠ j₀ → ∃ m ∈ S, m ≠ k₀ ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (p q : Fin D)
    (hγ : ∀ w : u64, w.getLsbD k₀.val =
      (if isXor then (U w p ^^ U w q) else (U w p && U w q)))
    (w : u64) (hZ : ∀ k ∈ S, w.getLsbD k.val = false), U w j₀ = false)

-- s6 card58_guessWires_vanish
#check (∀ (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
    (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 1)
    (w : u64) (hZ : ∀ k ∈ S_guess c, w.getLsbD k.val = false),
    (∀ j : Fin (digitWidth rs), digitBits rs (gw w) j = false) ∧
    (∀ r ∈ G_guess c, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        (Cslib.Circuits.Wire.gate r) = false))

-- s7 card58_minMixGate_contra
#check (∀ (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
    (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (r₀ : Fin c.size) (hr₀ : r₀ ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r₀ ≤ r)
    (a : Fin 64) (ha : c.outputs a = Cslib.Circuits.Wire.gate r₀)
    (hvan : ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
      (∀ j : Fin (digitWidth rs), digitBits rs (gw w) j = false) ∧
      (∀ r ∈ G_guess c, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
          (Cslib.Circuits.Wire.gate r) = false)), False)

#check @BitVec.twoPow
#check @Nat.pow_le_pow_right
