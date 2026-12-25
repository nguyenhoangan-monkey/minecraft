# Mathematical Context Briefing for Subgoal: `card58_obsLt5_hasGuessGate_impossible`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `card58_obsLt5_hasGuessGate_impossible`
- **Target Lean Declaration**:
```lean
theorem card58_obsLt5_hasGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobsCard : (S_obs c).card = 4)
    (hmixCard : (S_mix c).card = 2)
    (hGg : 1 ≤ (G_guess c).card)
    (hzero : G_const c = ∅ →
      ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)) : False
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard58 : (S_guess c).card = 58) : False`
- **Parent Blueprint**: If `nodes/regime_card58_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ :=
    concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 1) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by
      ext
      rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps11 (decorationObs 1 1) := decorationObs_1_1_props
  obtain ⟨hmr_pow, hsupp⟩ := mixed_radix_bounds rs
  obtain ⟨hinj, hne, hcap, hsum, hmixle, hobsSub⟩ :=
    circuit_basic_and_obs_lt_five hobs hsize hinv
  have hobs_le : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hmix_le : (S_mix c).card ≤ 3 :=
    hmixle.trans ((Finset.card_le_univ (G_mix c)).trans (by rw [Fintype.card_fin]; exact hsize))
  have hguess_le : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hcap.trans hprod_le)
  have hcases : (S_guess c).card = 56 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 58 := by
    omega
  rcases hcases with h56 | h57 | h58
  · exact regime_card56_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h56
  · exact regime_card57_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h57
  · have hw58 : digitWidth rs = 58 := hmr_pow 58 (by rw [h58] at hcap; omega)
    exact regime_card58_impossible hobs hw58 hsize hinv hinj hne hsum hmixle hobsSub h58

theorem regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard58 : (S_guess c).card = 58) : False :=
by
  have hgate_card : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
    have hd1 : Disjoint (G_const c) (G_obs c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [G_const, G_obs, Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.1
    have hd2 : Disjoint (G_guess c) (G_mix c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [G_guess, G_mix, Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.1
    have hd12 : Disjoint (G_const c ∪ G_obs c) (G_guess c ∪ G_mix c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_union, G_const, G_obs, G_guess, G_mix, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, hng⟩ | ⟨_, _, hng⟩ <;> rcases h2 with ⟨_, _, hg⟩ | ⟨_, _, hg⟩ <;> exact hng hg
    have huniv : (G_const c ∪ G_obs c) ∪ (G_guess c ∪ G_mix c) = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, G_const, G_obs, G_guess, G_mix,
        Finset.mem_filter, true_and]
      by_cases ho : wireUsesObs c (Cslib.Circuits.Wire.gate r) <;>
        by_cases hg : wireUsesGuess c (Cslib.Circuits.Wire.gate r) <;> simp [ho, hg]
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hobs_le : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hobsMix : (S_obs c).card + (S_mix c).card = 6 := by omega
  have hzero : G_const c = ∅ →
      ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false) :=
    fun hGc w g hg hwz =>
      card58_guessOnly_zero_on_S_guess hinv (by rw [hcard58, hw]) hGc w g hg hwz
  by_cases hobs5 : (S_obs c).card = 5
  · have hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) :=
      Finset.eq_of_subset_of_card_le hobsSub (by rw [hobs5]; decide)
    have hmix1 : (S_mix c).card = 1 := by omega
    by_cases hGg0 : (G_guess c).card = 0
    · exact card58_obs5_noGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsEq hmix1 hGg0
    · exact card58_obs5_hasGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsEq hmix1
        (by omega) hzero
  · have hmixGe2 : 2 ≤ (S_mix c).card := by omega
    by_cases hGg0 : (G_guess c).card = 0
    · exact card58_obsLt5_noGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsSub hobsMix
        hmixGe2 hmixle hGg0
    · have hobs4 : (S_obs c).card = 4 := by omega
      have hmix2 : (S_mix c).card = 2 := by omega
      exact card58_obsLt5_hasGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsSub hobs4
        hmix2 (by omega) hzero
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/card58_obsLt5_hasGuessGate_impossible/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/card58_obsLt5_hasGuessGate_impossible/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
> [!CAUTION]
> **STRICT LOCAL SCRATCH RULE**: NEVER write files to global `/tmp/` or `/var/tmp/`. All intermediate and trial scripts MUST stay in your assigned `scratch/` folder.

- You may inspect peer directories for status awareness (read-only):
  - Peer blueprint: `nodes/<peer_id>/scratch/blueprint.md`
  - Peer findings: `nodes/<peer_id>/findings.md`
  - Peer failure report: `nodes/<peer_id>/failure_report.md` (only exists where the verifier rejected a submission)
  - Peer compiler logs: `nodes/<peer_id>/logs/`

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
Complete direct elementary blueprint written to scratch/blueprint.md: rigidly forces c.size = 3, G_const = G_obs = empty, |G_guess| = 1, and G_mix = {r0, r1} both outputs, then refutes all cases via hzero, the unique missing low bit u < 5, low5, pair_pattern_lo, and pair_pattern_hi with zero subgoals needed.
```

## 7. Established Findings
- **Your own**: `nodes/card58_obsLt5_hasGuessGate_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/card58_obsLt5_hasGuessGate_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem mixed_radix_bounds (rs : List ℕ) :
    (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧
    (∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=submit --node_id=card58_obsLt5_hasGuessGate_impossible --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/card58_obsLt5_hasGuessGate_impossible/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=card58_obsLt5_hasGuessGate_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

