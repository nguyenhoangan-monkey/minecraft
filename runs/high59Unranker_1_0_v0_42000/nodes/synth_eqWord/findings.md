# Findings: synth_eqWord

## Revision 1 (informal planner)

- [established] Target is true and elementary; no children. Circuit: `e_i = (a_i ^^ b_i) ^^ true`
  (2 gates via two `Synthesis.binary ... Gf2Op.xor`, `true ∈ constBits`), then
  `Synthesis.foldr (fun a b => a && b) 1 hand (List.finRange w)` with seed `fun _ => true`
  (cost 0), per-index cost 2: total `(map (fun _ => 3) (finRange w)).sum + 0 = 3w` exactly.
- [established] `#check` probe (scratch/probe.lean) confirms `Cslib.Circuits.Synthesis.foldr`
  (shape in blueprint s4), `Synthesis.finset_fold`, `List.all_eq_true`, `List.mem_finRange`,
  `List.map_const'`, `List.sum_replicate`, `List.length_finRange`, `List.all_cons`,
  `BitVec.eq_of_getLsbD_eq`, `beq_iff_eq`, `Bool.eq_iff_iff`; `Std.Commutative/Associative`
  instances exist for `fun a b : Bool => a && b`.
- [established] Exhaustive simulation w = 0..4 (scratch/check_eq.py): 0 mismatches, gate count = 3w.
- Link identity: `(A x == B x) = foldr (fun i acc => e i x && acc) true (finRange w)` via
  list induction (`foldr && = List.all`), `List.all_eq_true`, `beq_iff_eq`,
  `BitVec.eq_of_getLsbD_eq`; `w = 0` covered uniformly.

## Formal prover (proved directly, no children)

- [established] Proved as the blueprint describes (s1-s9), with no divergence. Each bit's
  agreement wire is stated in simp normal form `!(a_i ^^ b_i)`, so `simp [gf2Interp]` closes the
  two-xor-gate target directly. Axioms: propext, Classical.choice, Quot.sound.
- [gotcha] In `List.foldr (fun i acc => ...)` written by hand over `List (Fin w)`, annotate
  `(i : Fin w)`: otherwise `getLsbD i` makes `i : ℕ` and Lean coerces the list through a `do`
  bind, which breaks `List.foldr_cons` and syntactic matching with `Synthesis.foldr`'s output.
