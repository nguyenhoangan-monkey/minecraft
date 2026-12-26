# Findings: card57_allMix_impossible

## Established Facts (Revision 1)
1. **Exact structural partition of `card57_allMix_impossible`**:
   - From `|G_const| = |G_obs| = |G_guess| = 0`, `|S_mix| = 2 ≤ |G_mix| = c.size ≤ 3`, `G_mix c = Finset.univ`, `c.size ∈ {2, 3}`, and `J := guessInIndices c` has `|J| = 57` with every `j ∈ J` mapping to a bit `m ∈ S_guess c` (`5 ≤ m.val`, `m ∉ S_mix c`).
   - Ordering the two mixed outputs `a, b ∈ S_mix c` (`5 ≤ a, b`, `a ≠ b`) by their gate indices gives `r_a.val < r_b.val < c.size ≤ 3`, so either `r_a.val = 0` (`r_b.val ∈ {1, 2}`, covering both `c.size = 2` and `c.size = 3`) or `(r_a.val, r_b.val) = (1, 2)` (`c.size = 3`).
   - When `r_a.val = 0`, Gate 0 immediately forces `isXor₀ = true`, `α₀ ∉ J`, and `W.digit w α₀ = w_a ^^ o_{i₀}(w)`, discharging the all-ones forcing disjunct of `hforce1` inline on `B1` via `pair_00_B1` and leaving a unified `D ≤ 58` refutation covering both `r_b = 1` and `r_b = 2` (`card57_allMix_gate0Out_D58_impossible`).
   - When `(r_a.val, r_b.val) = (1, 2)`, splitting on `α₀ ∈ J` vs `α₀ ∉ J` and (for `α₀ ∉ J`) on `hforce1` (`all-ones forcing` vs `D ≤ 58` with `isXor₀ = false` / `true`) gives four additional mutually independent, rigid subgoals:
     - `card57_allMix_out12_inJ_impossible`
     - `card57_allMix_out12_outJ_forcing_impossible` (refutes Gate 1 alone on `H`, not even needing Gate 2)
     - `card57_allMix_out12_outJ_D58_and_impossible`
     - `card57_allMix_out12_outJ_D58_xor_impossible` (unified 6-shape linear/AND-factor refutation)
2. **Programmatic verification (`scratch/verify_allMix.py`)**:
   - Verified bit-exact `Xoroshiro128++` `decorationObs 1 1` from `Minecraft/Reference.lean`: `obsTable11` has full GF(2) rank 64/64; all 6 `B0/B1` pair properties pass on all 64×64 pairs; `B0_twoPow_obs_shape_impossible` passes on all 262,080 non-degenerate triples; all 6 `WireShape6` AND-factor barriers pass on `B1`; all 32 `H`-restriction combinations are killed by `allOnes ^^^ 2^a`, `(0,0) ∈ B1`, or `(1,1) ∈ B1`; all 6 mixed Gate-1 pairs and `s6` Case (β) test seeds `2^a`, `2^a ^^^ 2^b` verified.
3. **Source attribution**: Proof structure adapted from `Minecraft/Decoration/Example_1_0.lean` and parent blueprint `nodes/regime_card57_impossible/scratch/blueprint.md`.

## Formal attempt 2 (prover): decomposition submitted

### Mathematical Strategy
Blueprint as written: s1 (structure extraction), s2 (Gate 0 outputs `w_a`), s8 (dispatch) are
proved inline in `-- [START_PROOF]`; **s5 is also proved inline** (see Divergence); s3, s4, s6, s7
are the four children.

### Proposed Lemmas (children)
- `card57_allMix_gate0Out_D58_impossible` (blueprint s3): outputs `a` at gate 0, `b` at gate `r_b ≥ 1`,
  `D ≤ 58`, extra digit `α₀ ∉ J` equal to `w_a ⊕ o_{i₀}`.
- `card57_allMix_out12_inJ_impossible` (s4): outputs at gates 1, 2; Gate 0 = `boolBin X₀ o_{i₀} w_{m₀}`.
- `card57_allMix_out12_outJ_D58_and_impossible` (s6): outputs at gates 1, 2; `α₀ ∉ J`, `D ≤ 58`, Gate 0 = `o_{i₀} ∧ α₀`.
- `card57_allMix_out12_outJ_D58_xor_impossible` (s7): same with Gate 0 = `o_{i₀} ⊕ α₀`.
Each fixes one rigid gate/output configuration with Gate 0 already solved, so it is a finite
1- or 2-gate case analysis plus the shared barriers (`obs_linear_ne_highBit`,
`B0_twoPow_obs_shape_impossible` in the blueprint). Re-audited case by case: all four statements are
true as written (blueprint §3 sketches verified pair by pair).

### Integration Plan
The glue builds `W` from `hinv` (choice), proves `G_mix = univ`, `2 ≤ c.size`, `|J| = 57`, orders the
two mixed outputs `a, b` by gate index (`ra < rb`), the `J`-spec (`m ≥ 5`, `m ≠ a, b`,
`digit = w_m`), and Gate 0 = `boolBin X₀ o_{i₀} (digit α₀)`. Then: `ra = 0` → s2 inline (X₀ = XOR, `α₀ ∉ J`,
all-ones branch killed on `B1`) → s3; `(ra, rb) = (1, 2)` → `α₀ ∈ J` → s4; `α₀ ∉ J` + all-ones → s5 inline;
`α₀ ∉ J` + `D ≤ 58` → s6 / s7 by `X₀`.

### Divergence
- **s5 proved inline** instead of as a child: it reuses the glue's gate-decomposition helper, and
  the 18 (wire class × wire class × AND/XOR) cases close with one `first` tactic over the test words
  `B1 r` and `allOnes ⊕ 2^a`. The `G_mix` hypothesis turned out unnecessary for it.
- Child signatures are stated with named binders instead of `∀ ... →` (same content). s3's `J`-spec
  only carries `m ≠ b` and s5 needed only `m ≠ a`, as in the blueprint.
- **Where the crux went**: the blueprint tags no `[CRUX]` (difficulty is spread over s3–s7). The hard
  parts — the GF(2) linear barrier via `lin_indep` and the `B0 ∪ {2^b}` barrier — live in children
  s3, s4, s6, s7, which keep the blueprint's sketches.
- Decompose gate: early-decomposition case. The four children are the blueprint's `[LEMMA]` steps,
  visible as separate results before any compile. The glue plus inline s5 compiled (4 verifier runs).

### Reusable compiled infrastructure (for the children)
`proof_scaffold.lean` here holds compiled `have`s that children can copy verbatim: `hwire_gate_lt` (a gate
reads only earlier gates), `hgf2_nonempty` (a nonconstant gate is `boolBin isXor v v'` with `v, v'` earlier
and support the union), `hinput_class`, `htr_out` / `htr_obs` / `htr_guess`, `hofNat_false`,
`hallOnes_xor_true`, and the `allOnes ⊕ 2^a` bit computation. Pitfall: inside `first | ... | ...`,
an unknown identifier is logged as an error, not treated as a tactic failure, so give every branch
the same bound names. Another pitfall: `simp` rewrites `getLsbD` into `[·]`, so `rw` obs-bit facts
before calling `simp`.
