# Blueprint: concreteUFast_to_gf2Fast
Revision: 1

## 1. Statement
For every gate budget `maxGates`, guess-space size `N`, output width `k` and decoder
`f : u64 → Fin N → BitVec k`: if `f` is computed by an affine-LUT circuit
(`ConcreteUFast u64 maxGates N k f`) with cost at most `maxGates`, then `f` is computed by a
GF(2) circuit (`Gf2Fast u64 maxGates N k f`) with at most `maxGates` gates.

This is exactly, with the arguments made explicit and `Obs := u64`, the already-proved public theorem

    concreteUFast_gf2Fast : ∀ {Obs : Type} {w : ℕ} [RawBits Obs w] {maxGates N k : ℕ}
      {f : Obs → Fin N → BitVec k}, ConcreteUFast Obs maxGates N k f → Gf2Fast Obs maxGates N k f

in `Minecraft/Computability/Unranker.lean` (line 769). Calibration: a one-line instantiation of an
existing library lemma; zero separable claims, no children.

## 2. Strategy
Instantiate `concreteUFast_gf2Fast` at `Obs := u64` (the `RawBits u64 64` instance is found by
typeclass inference). The mathematical content (an affine-LUT circuit of cost `c` is simulated by a
GF(2) circuit of size `≤ c`, via `LUTCircuit.exists_gf2`) is already proved there.

## 3. Proof

1. [s1] [CITE] concreteUFast_gf2Fast : ConcreteUFast Obs maxGates N k f → Gf2Fast Obs maxGates N k f.

   Proof term: `fun maxGates N k f h => concreteUFast_gf2Fast h`
   (tactic form: `intro h; exact concreteUFast_gf2Fast h`). All arguments of the library lemma are
   implicit, so they are inferred from `h`'s type.

   For reference (not needed by the prover), the library proof is: destructure
   `⟨rs, h, spec, hcost, hf⟩`, take `⟨d, hd, hsize⟩ := spec.circuit.exists_gf2`, and return
   `⟨rs, h, d, hsize.trans hcost, fun o g => by rw [hd]; exact hf o g⟩`.

## 4. Supporting Evidence & Positive Test Cases
`#check` probe (scratch/probe.lean, imports `Minecraft.Computability.Unranker` and
`Minecraft.Decoration.Definition`) elaborated without error:

    #check (fun maxGates N k f => @concreteUFast_gf2Fast u64 _ _ maxGates N k f :
      ∀ (maxGates N k : ℕ) (f : u64 → Fin N → BitVec k),
        ConcreteUFast u64 maxGates N k f → Gf2Fast u64 maxGates N k f)

i.e. the exact target type is inhabited by the library lemma. `#print axioms concreteUFast_gf2Fast`
reports only `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.

## 5. Adversarial Refutation & Falsification Attempts
- Could `u64` lack a `RawBits` instance, or have width other than what `Gf2Fast u64` uses? No: the
  probe elaborated with `_` for both, so the same instance is used on both sides.
- Could `Gf2Fast`/`ConcreteUFast` in the target refer to different (e.g. `Slop.lean`-local)
  definitions? The parent sketch imports `Minecraft.Computability.Unranker` and `Slop.lean` already
  calls `concreteUFast_gf2Fast hufast` at the same type at its line 294, so the names agree.
- Target is true (it is proved), so no refutation applies.

## 6. Freshness & Anti-Recycling Audit
No `[LEMMA]` steps; no failed subgoals exist (§6 empty); no unproved sibling cited. The only cited
declaration is a proved, sorry-free library theorem in the project.

## 7. Open Risks
None material. If the scaffold file does not import `Minecraft.Computability.Unranker`, the name is
not in scope; `Slop.lean` imports it (line 5).
