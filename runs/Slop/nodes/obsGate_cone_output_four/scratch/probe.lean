import Minecraft.Slop

#check @inputWires_castAdd
#check @BitVec.getLsbD_ofFnLE
#check @Cslib.Circuits.Program.trace_input
#check @Cslib.Circuits.Program.wireSupport_input
#check @Finset.card_le_one
#check @Finset.card_insert_le
#check @BitVec.getLsbD_ofNat
#check @BitVec.getLsbD_xor
#check @BitVec.getLsbD_allOnes
#check @BitVec.getLsbD_twoPow
#check @BitVec.getLsbD_zero
#check @Nat.testBit_lt_two_pow
#check @Fin.lt_def
#check @Bool.xor_comm
#check @Bool.xor_self
#check @Bool.and_self
#check @Bool.and_comm
#check @Bool.xor_false
#check @gf2Dot_xor
#check @gf2Dot_unit
#check @gf2Dot_zero
#check (fun (o : u64) => (rfl : RawBits.toBits o = o))
#check (fun (D : ℕ) (c : Gf2Circuit (64 + D) 64) (x : Fin (64 + D) → Bool) (k : Fin 64) =>
  (rfl : c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)))

-- s2 shape lemma
#check ∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1),
    (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 3 ∧
        (b = true → ∃ s ∈ G_const c, s < r) ∧
        ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            L.foldr (fun i acc => x (Fin.castAdd D i) ^^ acc) b) ∨
    (∃ (i : Fin 64) (Y : (Fin (64 + D) → Bool) → Bool), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            (x (Fin.castAdd D i) && Y x)) ∨
    (∃ (i j l : Fin 64), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            ((x (Fin.castAdd D i) && x (Fin.castAdd D j)) ^^ x (Fin.castAdd D l)))

-- A1 (suggested for the s2 planner)
#check ∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r)),
    (c.program.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + D) c.size),
      (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        (if isXor then (c.program.trace gf2Interp x v ^^ c.program.trace gf2Interp x v')
         else (c.program.trace gf2Interp x v && c.program.trace gf2Interp x v'))) ∧
      ((∃ i : Fin 64, v = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v = Cslib.Circuits.Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) ∧
      ((∃ i : Fin 64, v' = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v' = Cslib.Circuits.Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c)

-- E1
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs)
    (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val),
    k.val = 4 ∧ b = true

-- E3
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs) (i j l k : Fin 64)
    (hk : 4 ≤ k.val)
    (h : ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val)
      = w.getLsbD k.val), False

-- E2 (existing node card57_obs_and_highBit)
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs),
    ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val

-- s1 existing node card57_gf2_gate_cases
#check ∀ {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g),
    (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
      (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
         else (p.trace gf2Interp x v && p.trace gf2Interp x v'))
