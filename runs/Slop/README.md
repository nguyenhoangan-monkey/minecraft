# `runs/Slop`

Companion notes for the proved theorem

```lean
public theorem example_1_0 : ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)
```

in [`Minecraft/Decoration/Example_1_0.lean`](../../Minecraft/Decoration/Example_1_0.lean).
The Lean file is the source of truth. These notes record the four-layer argument,
the current lemma names and signatures, and a few independent numerical checks.

`Minecraft/Slop2.lean`, `Minecraft/Slop3.lean`, and `Minecraft/Slop4.lean` are
later targets. Slop2 and Slop4 reuse the `(1, 0)` circuit infrastructure recorded
here; Slop3 is SeedSpace arithmetic and does not import this circuit layer.

## Four layers

1. **Pure `BitVec` / `Bool` / `Fin` / mixed-radix.** Bit identities, GF(2) masks,
   `Gate1Arg` / `Gate1Pair` shapes, `digitWidth_of_prod_eq_two_pow`, and
   `digitBits_allOnes_forcing`.
2. **Pure `DecObsProps`.** The 64-seed certificate
   `decorationSeed_empirical_props` and the abstract observation exclusions
   (`obs_and_ne_highBit` through `gate1_covered_xor_impossible`).
3. **Pure circuit / wire layer.** Support partitions `G_*` / `S_*`, `InvWitness`,
   GF(2) gate decompositions, small obs-only cones, and mixed-gate shapes.
4. **Regime orchestrators and `example_1_0`.** `obsOnly_gate_bounds`, the
   card-58 regime, the all-three-mixed-gates regime, and the main theorem.

`concreteUFast_gf2Fast` is public in `Minecraft.Computability.Unranker`.
`gf2InnerProduct` and `gf2Dot_*` come from `Minecraft.Computability.CircuitIR`.

## Proof sketch of `example_1_0`

Unpack `DecorationSeedTheorem 1 0 3 (2 ^ 58)`. Convert the circuit decoder to a
GF(2) circuit of size at most 3 via `concreteUFast_gf2Fast`. The resulting
circuit inverts `decorationObs 1 0`. Apply `decorationSeed_empirical_props` and
`obsOnly_gate_bounds`. Either `|S_guess| = 58`, in which case
`digitWidth_of_prod_eq_two_pow` gives `digitWidth rs = 58` and
`mixed_regime_card58_impossible` closes the branch, or
`S_obs = {0,1,2,3}`, `|S_guess| = 57`, and `|S_mix| = 3`, in which case
`mixed_allThree_impossible` closes the branch.

## Node map

| Node | Layer | Role |
| --- | --- | --- |
| `example_1_0` | 4 | Main theorem |
| `digitWidth_of_prod_eq_two_pow` | 1 | `rs.prod = 2^M` implies `digitWidth rs = M` |
| `digitBits_allOnes_forcing` | 1 | All-ones forcing when `rs.prod ≤ 2^{M+1}` |
| `decorationSeed_empirical_props` | 2 | 64-seed certificate for `DecObsProps` |
| `obs_exclusions` | 2 | Abstract observation exclusions and extra-wire lemmas |
| `circuitInverts_basic` | 3 | Inversion implies injective non-constant outputs and `2^\|S_guess\| ≤ rs.prod` |
| `circuit_wire_layer` | 3 | Partitions, `InvWitness`, gate shapes, small cones |
| `obsInput_output_lt_four` | 4 | Direct observation-input outputs are bits `< 4` |
| `obsGate_cone_output_four` | 4 | Small obs-only cones output a high bit only as bit 4 with a constant gate |
| `obsGate_after_w4_not_high` | 4 | Guess-free gates after bit 4 cannot output bits `≥ 5` |
| `obsGates_three_high_card_le_one` | 4 | Size `≤ 3` circuits have at most one obs-only high output |
| `obsOnly_gate_bounds` | 4 | Split into card-58 or all-three-mixed |
| `card58_regimeA_impossible` | 4 | Card-58 Subregime A |
| `card58_firstMixedOutput_impossible` | 4 | Card-58 Subregime B1 |
| `card58_secondGateOutput_impossible` | 4 | Card-58 Subregime B2 |
| `card58_oneGuessGate_impossible` | 4 | Card-58 Subregime B3 |
| `mixed_regime_card58_impossible` | 4 | Card-58 orchestrator |
| `mixed_allThree_impossible` | 4 | All-three-mixed-gates orchestrator |

Each node directory holds `findings.md`, `scratch/blueprint.md`, and
`proof_scaffold.lean`. The scaffold only `#check`s the current declaration.
Python scripts, where present, are independent numerical checks against
`Example_1_0.lean` or against the mixed-radix definitions.

## Current signatures used by the main theorem

```lean
lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M

lemma digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false

lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0)

lemma obsOnly_gate_bounds {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hle : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3))

lemma mixed_regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hw : digitWidth rs = 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hguess : (S_guess c).card = 58)
    (hreg : /- Subregime A or B -/) : False

lemma mixed_allThree_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hprod : rs.prod ≤ 2 ^ ((S_guess c).card + 1)) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 3) : False
```
