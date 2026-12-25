import Minecraft.Slop

#check fun (D : ℕ) (c : Gf2Circuit (64 + D) 64) (x : Fin (64 + D) → Bool) (k : Fin 64) =>
  (rfl : c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k))
#check ∀ (obs : u64 → u64) (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
      c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val),
    Function.Injective c.outputs
#check ∀ (obs : u64 → u64) (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
      c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val),
    ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty
#check ∀ (obs : u64 → u64) (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
      c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val),
    2 ^ (S_guess c).card ≤ rs.prod
#check ∀ (obs : u64 → u64) (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (hinv : CircuitInverts obs rs c),
    ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
      c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val
#check @Fin.natAdd
#check @Fin.natAdd_mk
#check @BitVec.eq_of_getLsbD_eq
#check @Fin.eta
#check @Finset.mem_filter
#check @Finset.Nonempty
#check @Finset.eq_empty_iff_forall_notMem
#check @Bool.false_ne_true
#check @dif_pos
#check (inferInstance : Fintype ((S : Finset (Fin 64)) → Bool))
