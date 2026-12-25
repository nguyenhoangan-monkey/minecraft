import Minecraft.Slop

#check @Cslib.Circuits.Program.lines_eval
#check @Cslib.Circuits.Program.trace_input
#check @Cslib.Circuits.Program.wireSupport_input
#check @BitVec.getLsbD_twoPow
#check @BitVec.getLsbD_zero
#check @BitVec.getLsbD_ofFnLE
#check @inputWires_castAdd
#check @List.foldr_append
#check @Bool.xor_assoc
#check @Bool.and_comm
#check @Finset.mem_biUnion
#check @Classical.choose_spec
#check @DecObsProps.low_eq4
#check (fun (x : u64) => (RawBits.toBits x : BitVec 64))
#check ∀ (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (x : Fin (64 + digitWidth rs) → Bool) (k : Fin 64),
  c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)

-- child: table lemma
#check ∀ (obs : u64 → u64)
    (hlow4 : ∀ w : u64, (obs w).getLsbD 4 = !(w.getLsbD 4))
    (hAff : ∀ (L : List (Fin 64)), L.length ≤ 4 → ∀ (b : Bool) (k : Fin 64), 4 ≤ k.val →
      (∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) →
      k.val = 4 ∧ b = true)
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (k : Fin 64) (hk : 5 ≤ k.val) (op : Gf2Op) (A : Fin (gf2Sig.Arity op) → u64 → Bool)
    (hA : ∀ a, (∃ i : Fin 64, ∀ w : u64, A a w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, A a w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A a w = b)
    (h : ∀ w : u64, gf2Interp op (fun a => A a w) = w.getLsbD k.val), False

-- child: atoms lemma
#check ∀ (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
    (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w)
    (r : Fin c.size)
    (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate j →
      c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b)
    (a : Fin (gf2Sig.Arity (c.program.lines r).op)),
    (∃ i : Fin 64, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        ((c.program.lines r).wires a) = (obs w).getLsbD i.val) ∨
    (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        ((c.program.lines r).wires a) = w.getLsbD 4) ∨
    ∃ b : Bool, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
        ((c.program.lines r).wires a) = b

-- child: E1 (sibling blueprint statement)
#check ∀ (obs : u64 → u64) (hobs : DecObsProps obs)
    (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val),
    k.val = 4 ∧ b = true
