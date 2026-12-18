# Orchestrator Log: decorationSeedBitMatrix_columnGram_bound

## 1. Lifecycle Checklist
- [x] [PHASE 1: INIT] Proof graph initialized (`init_graph`)
- [x] [PHASE 2: DISPATCH] Dispatch loop running
- [ ] [PHASE 3: ASSEMBLE] Unified proof assembled (`assemble`)
- [ ] [PHASE 4: VERIFY] Independent verifier passed (0 sorry, standard axioms)
- [ ] [PHASE 5: COMPLETE] Final report delivered

## 2. Chronological Milestones & Event Log
- [ARCHIVE] Run 1 (root `splitState_approxRank_barrier_conjecture`, problem file
  `Minecraft/Decoration/SplitStateApproxRankBarrier.lean`) is archived unchanged at
  `archive/run1_approxRank_root/`, including its graph, nodes, log and problem copy. Its
  kernel-checked reduction was integrated into the repo. The only open piece left was
  `decorationSeedBitMatrix_columnGram_bound`, which got 3 informal dispatches, all `failed`.
  The 4th dispatch was stopped by the user and its claim released.
- [INIT] Problem root `/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/SplitStateApproxRankBarrier`.
  The problem file is now `Minecraft/Decoration/Conjectures.lean` and the root id is
  `decorationSeedBitMatrix_columnGram_bound`.
  - The working copy `problem.lean` differs from the original in two lines. One adds
    `set_option maxHeartbeats 4000000` after the import. The other turns the theorem's `/--`
    docstring opener into `/-`: the header ends right before the theorem, and a dangling doc
    comment there breaks any scaffold whose definitions block begins with `open`.
  - The proved corollary `splitState_approxRank_barrier_conjecture` comes after the root, so
    `init_graph` leaves it out of the graph.
  - A non-`module` problem file can unfold `decorationSeedBitMatrix` and `splitWorldSeed`.
    The repo's private helper lemmas are not visible.
- [CONTEXT] Seeded `nodes/decorationSeedBitMatrix_columnGram_bound/findings.md` with run 1's
  evidence, structural facts and closed routes R1–R12. It points to the archived scripts and
  blueprints.
- [RESUME] Session 2: no stranded claims (inspect: 1 node, 0 claimed).
- [DISPATCH] worker A → `decorationSeedBitMatrix_columnGram_bound`, phase `informal`,
  role `lemma_informal_prover` (dispatch #1 in this graph). Session ended before it recorded
  an action; scratch held only `#check` probes and a Python port.
- [RESUME] Session 3: claim still held, logs empty, no worker alive. Released the stranded claim.
- [DISPATCH] worker B → `decorationSeedBitMatrix_columnGram_bound`, phase `informal`,
  role `lemma_informal_prover` (dispatch #2). Stopped on purpose before any action.
  Claim released. Not re-dispatched.
- [NO_PROGRESS: decorationSeedBitMatrix_columnGram_bound after 2 dispatches]
  Both earlier informal claims recorded 0 actions. `logs/` is empty. Neither
  worker failed inside the tool: dispatch #1 died with the session, dispatch #2
  was stopped before it submitted. Dispatching again.
- [DISPATCH] `3bc65f1b-cd79-4ad2-83e1-34e46bb0d24b` → `decorationSeedBitMatrix_columnGram_bound`,
  phase `informal`, role `lemma-informal-prover` (dispatch #3, 0 actions recorded so far).
  Stopped on purpose. Claim released. Not re-dispatched.
- [RESUME] User asked to prove `Minecraft/Decoration/Conjectures.lean`. Graph idle:
  1 node, 0 claimed. No stranded claims.
- [NO_PROGRESS: decorationSeedBitMatrix_columnGram_bound after 3 dispatches]
  Still 0 actions recorded. The three prior informal dispatches were stopped
  before submission (`logs/` empty), not refused by the tool. Dispatching again.
- [DISPATCH] `0c3492d8-4de4-4609-8271-63b4a51898c7` → `decorationSeedBitMatrix_columnGram_bound`,
  phase `informal`, role `lemma-informal-prover` (dispatch #4).
- [STEER] User: decompose `decorationSeedBitMatrix_columnGram_bound` into smaller
  lemmas; do not solve the whole bound in one informal or formal proof.
  `native_decide` is allowed on small formal pieces. Follow-up sent to the
  planner holding the node (`bc-a65692c5-e673-503e-8dac-01fc09556337`, resume of
  `0c3492d8-4de4-4609-8271-63b4a51898c7`). Repeat on every later dispatch.
- [RETURN] `bc-a65692c5-e673-503e-8dac-01fc09556337` recorded `planned` on
  `decorationSeedBitMatrix_columnGram_bound` (4 dispatches / 1 action). Phase is
  now `formal`. Blueprint lemmas s1–s6 and s8–s11, crux s11 `higherBit_rowEnergy`;
  s7 and s12 are elementary glue. No children yet.
- [DISPATCH] `bc-4a4ac823-a918-540a-a6f3-3e1c571057dc` → `decorationSeedBitMatrix_columnGram_bound`,
  phase `formal`, role `lemma-proof-worker` (dispatch #5). Told to submit the
  blueprint's `[LEMMA]` steps as subgoals and keep `native_decide` to small
  inline pieces.
- [RETURN] `bc-4a4ac823-a918-540a-a6f3-3e1c571057dc` recorded `submit` with a
  filled subgoal block (5 dispatches / 2 actions). Parent is `formal_sketched`,
  phase `review`. Ten children, held until review:
  `reducedChunk_one_odd`, `signMatrix_rowColumn_invariant`,
  `splitWorldSeed_bit_splits`, `linearForm_highBit_shift`,
  `decoration_energy_eq_linearForm`, `rowGram_xor_decomposition`,
  `oddPair_bit1_eq_bit33`, `reducedSum_bit1_mod4`, `bottomBit_rowEnergy`,
  `higherBit_rowEnergy`. Inline glue is the zero-difference identity and
  `m n² + 7 m n (m − 1) ≤ 7 m n (m + n)`. Findings note a sign correction:
  `bitSign (β₁ ^^ β₂) = -(bitSign β₁ * bitSign β₂)`, absorbed by row/column
  sign invariance.
- [DISPATCH] `bc-ba85889b-268d-505e-94b7-acd7c1cc7e05` → `decorationSeedBitMatrix_columnGram_bound`,
  phase `review`, role `lemma-decomposition-reviewer` (dispatch #6).
  Children stay held. Nothing else is claimable.
- [REVIEW] `bc-ba85889b-268d-505e-94b7-acd7c1cc7e05` recorded `approved` on
  `decorationSeedBitMatrix_columnGram_bound` (6 dispatches / 3 actions). Parent
  is `blocked`. Ten children released.
- [DISPATCH] informal pool, 8 of 10. Waiting: `bottomBit_rowEnergy`,
  `higherBit_rowEnergy`.
  - `bc-f61d275e-7e4c-5870-bafe-3d48d118ed6c` → `reducedChunk_one_odd`
  - `bc-ddd08b69-0d2e-50db-8d7c-bce8b371f8b4` → `signMatrix_rowColumn_invariant`
  - `bc-c10c9f14-8ca5-5787-a4ef-3c02557f40e9` → `splitWorldSeed_bit_splits`
  - `bc-d6dd96fd-7eea-512d-b0b0-356d76bd60fa` → `linearForm_highBit_shift`
  - `bc-970bec1f-214a-51c3-ae22-915738c50e14` → `decoration_energy_eq_linearForm`
  - `bc-df521ab6-fccf-557f-86ed-d544ba5b59f9` → `rowGram_xor_decomposition`
  - `bc-b950cb02-43a4-51d8-b5b3-419167eb71d2` → `oddPair_bit1_eq_bit33`
  - `bc-6a229c78-21a9-5763-a99b-e9b923d5097a` → `reducedSum_bit1_mod4`
- [RETURN] `bc-f61d275e-7e4c-5870-bafe-3d48d118ed6c` recorded `planned` on
  `reducedChunk_one_odd` (1 dispatch / 1 action). Phase is `formal`. Crux lemma
  `u64_odd_of_shift_ctz`; the rest is `k ≤ 43 → k < 64` and the `Nat.le_total` split.
- [DISPATCH] `bc-040f204d-58b4-5837-bae4-543850c8faed` → `reducedChunk_one_odd`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Subgoal `u64_odd_of_shift_ctz`; `native_decide`
  only on the elementary glue. Pool is full again. Still waiting:
  `bottomBit_rowEnergy`, `higherBit_rowEnergy`.
- [RETURN] `bc-6a229c78-21a9-5763-a99b-e9b923d5097a` recorded `planned` on
  `reducedSum_bit1_mod4` (1 dispatch / 1 action). Phase is `formal`. No `[LEMMA]`:
  bit 1 of `cX'*a + cZ'*b` for odd `a,b` is a constant mod-4 function of the four
  inputs. Twelve admissible residue pairs match; dropping either oddness hypothesis fails.
- [DISPATCH] `bc-f28f789c-9bdd-594d-a11b-debdccf3d553` → `reducedSum_bit1_mod4`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Prove inline; `native_decide` allowed on the
  finite residue check. Pool full. Still waiting: `bottomBit_rowEnergy`,
  `higherBit_rowEnergy`.
- [RETURN] `bc-df521ab6-fccf-557f-86ed-d544ba5b59f9` recorded `planned` on
  `rowGram_xor_decomposition` (1 dispatch / 1 action). Phase is `formal`.
  Three lemmas: `rowDiffEnergy_zero`, `rectangleForm_eq_rowInner`, crux
  `rowDiffEnergy_sum_eq_rowInner`. The `7mn` bound stays with the parent.
- [DISPATCH] `bc-a44539a0-267e-596e-8cbd-8eac8d04a755` → `rowGram_xor_decomposition`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Those three lemmas as subgoals.
  Pool full. Still waiting: `bottomBit_rowEnergy`, `higherBit_rowEnergy`.
- [RETURN] `bc-ddd08b69-0d2e-50db-8d7c-bce8b371f8b4` recorded `planned` on
  `signMatrix_rowColumn_invariant` (1 dispatch / 1 action). Phase is `formal`.
  No `[LEMMA]`: row and column signs that square to 1 leave every
  `rowDiffEnergy` and `rectangleForm` unchanged. The hypothesis `S² = 1` is unused.
- [DISPATCH] `bc-fe85f64d-d9ec-522f-8f8e-848e2f029c2e` → `signMatrix_rowColumn_invariant`,
  phase `formal`, role `lemma-proof-worker` (dispatch #2). Prove inline.
  Pool full. Still waiting: `bottomBit_rowEnergy`, `higherBit_rowEnergy`.
- [RETURN] `bc-040f204d-58b4-5837-bae4-543850c8faed` recorded `submit` with one
  child on `reducedChunk_one_odd` (2 dispatches / 2 actions). Phase is `review`.
  Child `u64_odd_of_shift_ctz` is held. Glue is `k ≤ 43 → k < 64`, the
  `Nat.le_total` split, and `And.intro`.
- [DISPATCH] `bc-173ab636-cae8-57d5-a229-6758399b5add` → `reducedChunk_one_odd`, phase `review`, role
  `lemma-decomposition-reviewer` (dispatch #3). Pool full. Still waiting:
  `bottomBit_rowEnergy`, `higherBit_rowEnergy`.
- [RETURN] `bc-c10c9f14-8ca5-5787-a4ef-3c02557f40e9` recorded `planned` on
  `splitWorldSeed_bit_splits` (1 dispatch / 1 action). Phase is `formal`.
  Lemmas `u64_lowMask_getLsbD_ge` and crux `u64_shiftedField_getLsbD`; the glue
  evaluates the three OR operands and splits on the column window.
- [DISPATCH] `bc-90c649b3-9e36-59af-8ec9-b321c6ec896a` → `splitWorldSeed_bit_splits`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Those two lemmas as subgoals.
  Pool full. Still waiting: `bottomBit_rowEnergy`, `higherBit_rowEnergy`.
- [RETURN] `bc-a44539a0-267e-596e-8cbd-8eac8d04a755` recorded `submit` with three
  children on `rowGram_xor_decomposition` (2 dispatches / 2 actions). Phase is
  `review`. Held: `rowDiffEnergy_zero`, `rectangleForm_eq_rowInner`,
  `rowDiffEnergy_sum_eq_rowInner`. Glue is `Eq.trans`, `Finset.sum_erase_add`
  at `0`, and `add_comm`.
- [DISPATCH] `bc-280080e8-e5a3-5715-8f2b-f5f00fd73180` → `rowGram_xor_decomposition`, phase `review`, role
  `lemma-decomposition-reviewer` (dispatch #3). Pool full.
- [RETURN] `bc-fe85f64d-d9ec-522f-8f8e-848e2f029c2e` recorded `submit` with an
  empty subgoal block on `signMatrix_rowColumn_invariant` (2 dispatches / 2
  actions). Status `formal_proved`. Axioms reported: `propext`, `Classical.choice`,
  `Quot.sound`. First proved node in the graph.
- [NOTE] `decoration_energy_eq_linearForm` was already `formal` when claimed
  (1 action recorded). Its informal return was not in this notification.
- [DISPATCH] `bc-9c3f25b0-38be-5046-bc77-1f1f393ed64f` → `decoration_energy_eq_linearForm`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Crux subgoal
  `decorationSign_eq_neg_world_mul_linear`; cite the proved
  `signMatrix_rowColumn_invariant` instead of redeclaring it.
- [DISPATCH] `bc-a66136df-efb5-5537-88c4-33fac2a565f2` → `bottomBit_rowEnergy`, phase `informal`, role
  `lemma-informal-prover` (dispatch #1). Told to split further.
  `higherBit_rowEnergy` still waiting.
- [RETURN] `bc-970bec1f-214a-51c3-ae22-915738c50e14` recorded `planned` on
  `decoration_energy_eq_linearForm`. Already claimed for formal by
  `bc-9c3f25b0-38be-5046-bc77-1f1f393ed64f`. Sign factorization: bit `j` of
  `decorationSeed` is the xor of the linear-form bit and the world-seed bit;
  `bitSign` turns that xor into a product with one minus; the proved
  `signMatrix_rowColumn_invariant` removes the row or column factor.
- [REVIEW] `reducedChunk_one_odd` is `blocked` (3 dispatches / 3 actions).
  Approval reason: `u64_odd_of_shift_ctz` drops `min`, the second chunk, and
  `43`. Child released.
- [DISPATCH] `bc-5d66ad96-70ce-548b-9a31-8e321189f7d5` → `u64_odd_of_shift_ctz`, phase `informal`, role
  `lemma-informal-prover` (dispatch #1).
- [DISPATCH] `bc-e2bdf2bd-34f4-503a-9c89-ac783670ce1c` → `higherBit_rowEnergy`, phase `informal`, role
  `lemma-informal-prover` (dispatch #1). Told to split the crux. Pool full.
- [REVIEW] `bc-280080e8-e5a3-5715-8f2b-f5f00fd73180` recorded `approved` on
  `rowGram_xor_decomposition` (3 dispatches / 3 actions). Node is `blocked`.
  Children released and waiting for a slot: `rowDiffEnergy_zero`,
  `rectangleForm_eq_rowInner`, `rowDiffEnergy_sum_eq_rowInner`.
  Pool is full (8 claimed), so they were not claimed this turn.
- [NOTE] The `reducedChunk_one_odd` approval notification matches the review
  already recorded. `u64_odd_of_shift_ctz` is already being planned.
- [RETURN] `bc-f28f789c-9bdd-594d-a11b-debdccf3d553` recorded `submit` with an
  empty subgoal block on `reducedSum_bit1_mod4` (2 dispatches / 2 actions).
  Status `formal_proved`. Bit 1 of the sum depends only on the four inputs
  modulo 4; twelve `Fin 4` pairs checked by `decide`. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.
- [NOTE] `linearForm_highBit_shift` was already `formal` when claimed
  (1 action recorded). Its informal return was not in this notification.
- [DISPATCH] `bc-5b491fcb-5276-5ef8-ab9a-540e9ade1736` → `linearForm_highBit_shift`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Subgoals
  `ushiftRight_shiftLeft_of_le_ctz` and `shiftLeft_mul`. Pool full.
  Still waiting: `rowDiffEnergy_zero`, `rectangleForm_eq_rowInner`,
  `rowDiffEnergy_sum_eq_rowInner`.
- [RETURN] `bc-d6dd96fd-7eea-512d-b0b0-356d76bd60fa` recorded `planned` on
  `linearForm_highBit_shift`. Already held in formal by
  `bc-5b491fcb-5276-5ef8-ab9a-540e9ade1736`. Word equality: trailing zeros give
  `chunkX = (chunkX >>> k) <<< k`, multiplication by 16 adds four shift places,
  and the shift passes through the product and the sum. Dropping the
  trailing-zero bound, `k + 4 < j`, or `j < 64` each fails on a one-word witness.
- [DISPATCH] `bc-e67d80de-a7dd-53de-bf8f-5082cc7e40e3` → `rectangleForm_eq_rowInner`,
  phase `informal` (dispatch #1).
- [DISPATCH] `bc-22a6d1b5-78a9-56d9-af34-d4196ba88551` → `rowDiffEnergy_sum_eq_rowInner`,
  phase `informal` (dispatch #1). Crux reindex along `finXor`.
- [RELEASE] `rowDiffEnergy_zero` returned to the queue. A third claim would have
  made 9 workers; the cap is 8. It waits for the next free slot.
- [RETURN] `bc-b950cb02-43a4-51d8-b5b3-419167eb71d2` recorded `planned` on
  `oddPair_bit1_eq_bit33` (1 dispatch / 1 action). Phase is `formal`. Bit 1 of
  each odd `nextLongJ` output is bit 33 of that call's second `next64`. Lemmas:
  crux `signExtend32_toNat_mod` and `shiftLeft32_add_toNat_mod`. Not claimed
  this turn; the free slot went to review.
- [NOTE] `splitWorldSeed_bit_splits` is in `review` (3 dispatches / 2 actions)
  with children `u64_lowMask_getLsbD_ge` and `u64_shiftedField_getLsbD`. The
  formal submission notification has not arrived; the graph already records it.
- [DISPATCH] `bc-b4eda2c3-7b2c-5f02-af57-6fbf1a2b1a43` → `splitWorldSeed_bit_splits`, phase `review`, role
  `lemma-decomposition-reviewer` (dispatch #3). Pool full.
  Waiting: `oddPair_bit1_eq_bit33`, `rowDiffEnergy_zero`.
- [RETURN] `bc-90c649b3-9e36-59af-8ec9-b321c6ec896a` recorded `submit` with two
  children on `splitWorldSeed_bit_splits`. Review was already claimed by
  `bc-b4eda2c3-7b2c-5f02-af57-6fbf1a2b1a43`. Glue is the window arithmetic and
  the case split: for `5+k ≤ j < 64` the mask bit is false and `j` lies in
  exactly one of the column window and the row window.
- [RELEASE] Briefly claimed `rowDiffEnergy_zero` and `oddPair_bit1_eq_bit33`
  while 8 workers were already running, then released both. They stay queued.
- [RETURN] `bc-5d66ad96-70ce-548b-9a31-8e321189f7d5` recorded `planned` on
  `u64_odd_of_shift_ctz` (1 dispatch / 1 action). Phase is `formal`. No child:
  `t < 64` kills the zero vector, `getLsbD_true_ctz_of_ne_zero` puts a 1 at
  index `t`, and `getLsbD_ushiftRight` moves it to the residue.
- [DISPATCH] `bc-27399303-4d50-5a23-8c4f-574562d32bea` → `u64_odd_of_shift_ctz`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Prove inline; `native_decide` allowed.
  Pool is back at 8. Waiting: `oddPair_bit1_eq_bit33`, `rowDiffEnergy_zero`.
- [RETURN] `bc-27399303-4d50-5a23-8c4f-574562d32bea` recorded `submit` with an
  empty subgoal block on `u64_odd_of_shift_ctz` (2 dispatches / 2 actions).
  Status `formal_proved`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
  Third proved node confirmed by this report. Inspect now says 4 proved; the
  extra one has not been named by a return yet.
- [DISPATCH] `bc-233c271d-9215-555b-8dfb-66acfca923a1` → `rowDiffEnergy_zero`, phase `informal`, role
  `lemma-informal-prover` (dispatch #3, 0 actions). Pool back at 8.
  Still queued in formal: `oddPair_bit1_eq_bit33`.
- [REVIEW] `bc-b4eda2c3-7b2c-5f02-af57-6fbf1a2b1a43` recorded `approved` on
  `splitWorldSeed_bit_splits` (3 dispatches / 3 actions). Node is `blocked`.
  Children released: `u64_lowMask_getLsbD_ge` and crux `u64_shiftedField_getLsbD`.
  Glue uses the mask once and the shift at both field offsets, then splits on
  `j < 5 + k + lBits`.
- [DISPATCH] `bc-e8f21934-49be-50c1-95ab-9d057cfb3deb` → `u64_lowMask_getLsbD_ge`, phase `informal`, role
  `lemma-informal-prover` (dispatch #1). Pool back at 8.
  Still queued: `u64_shiftedField_getLsbD`, `oddPair_bit1_eq_bit33`.
- [RETURN] `bc-9c3f25b0-38be-5046-bc77-1f1f393ed64f` recorded `submit` with one
  child on `decoration_energy_eq_linearForm` (2 dispatches / 2 actions). Phase
  is `review`, not claimed this turn. Child
  `decorationSign_eq_neg_world_mul_linear`: at each cell, `decorationSign`
  equals `(- bitSign of world bit j) * reducedLinearSign`. The glue builds the
  row or column sign from `hworld` and replays `signMatrix_rowColumn_invariant`
  locally because that proved lemma is not in this node's header.
- [RETURN] `bc-5b491fcb-5276-5ef8-ab9a-540e9ade1736` recorded `submit` with two
  children on `linearForm_highBit_shift`. Review was already claimed by
  `bc-508f06a3-2767-5348-a174-a20e5b4b06d2`. The word equality is a left shift by
  `k + 4`. Bit `j` of that word is bit `j - k - 4` of the reduced sum because
  `k + 4 < j < 64`. Inline: `16 = BitVec.twoPow 64 4` from `k ≤ 43`, then
  `getLsbD_shiftLeft`. Pool stays at 8. No new claim.
- [DISPATCH] `bc-eb98f6b2-ecb9-5efc-8271-7f7414af8785` → `u64_shiftedField_getLsbD`, phase `informal` (dispatch #1).
- [DISPATCH] `bc-508f06a3-2767-5348-a174-a20e5b4b06d2` → `linearForm_highBit_shift`, phase `review`, role
  `lemma-decomposition-reviewer` (dispatch #3). Pool at 8.
  `decoration_energy_eq_linearForm` remains unclaimed in review.
- [RETURN] `bc-e67d80de-a7dd-53de-bf8f-5082cc7e40e3` recorded `planned` on
  `rectangleForm_eq_rowInner` (1 dispatch / 1 action). Phase is `formal`. No
  further lemma: expand squares with `pow_two` and `Finset.sum_mul_sum`,
  separate factors with `mul_mul_mul_comm`, package index pairs with
  `Fintype.sum_prod_type`, and swap them with one `Finset.sum_comm`. No entry
  hypothesis. Not claimed this turn.
- [DISPATCH] `bc-d6b0a7e7-58c5-5e29-9a6e-5ae361d21b33` → `decoration_energy_eq_linearForm`, phase `review`, role
  `lemma-decomposition-reviewer` (dispatch #3). Pool at 8.
  `rectangleForm_eq_rowInner` waits in formal.
- [RETURN] `bc-22a6d1b5-78a9-56d9-af34-d4196ba88551` recorded `planned` on
  `rowDiffEnergy_sum_eq_rowInner` (1 dispatch / 1 action). Phase is `formal`.
  No child: unfold the energy sum, commute `Δ` past `h`, and rename `Δ` by
  `Δ ↦ finXor h Δ`. Holds for every real matrix, including `p = 0` and `q = 0`,
  with no `S² = 1` hypothesis. Not claimed this turn.
- [DISPATCH] `bc-9541804e-23e8-5a77-bede-04a4bee9bcce` → `rectangleForm_eq_rowInner`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Prove the sum rearrangement inline.
  Pool at 8. `rowDiffEnergy_sum_eq_rowInner` waits in formal.
- [REVIEW] `bc-508f06a3-2767-5348-a174-a20e5b4b06d2` recorded `approved` on
  `linearForm_highBit_shift` (3 dispatches / 3 actions). Node is `blocked`.
  Children released: `ushiftRight_shiftLeft_of_le_ctz` (one trailing-zero
  divisibility) and `shiftLeft_mul` (four `BitVec` monoid rewrites). Neither
  exists for `BitVec` in Init. Glue uses the round-trip on both chunks and the
  shift through both products, then `getLsbD_shiftLeft`.
- [DISPATCH] `bc-db315b6a-c01d-5c5c-9a26-e6a216f71e08` → `ushiftRight_shiftLeft_of_le_ctz`, phase `informal` (dispatch #1).
- [DISPATCH] `bc-567df7f9-5382-5a9a-9463-64b5891faa28` → `shiftLeft_mul`, phase `informal` (dispatch #1).
  Pool at 8.
- [RETURN] `bc-a66136df-efb5-5537-88c4-33fac2a565f2` recorded `failed` on
  `bottomBit_rowEnergy` (1 dispatch / 1 action). Phase returned to `informal`.
  Closed: ANF degree 6–8 on 8-bit windows; row-bit derivative degree 7–8;
  `mix64` not bijective on the high byte; Cauchy–Schwarz over 8-column blocks
  loses `2^(lBits-8)`; the pointwise bound is false (correlation 74 against
  `√(7·256) ≈ 42.3` at `Δ = 236`, row 85). Same scans stay under the L2 budget
  (`max E/(mn)` is 1.5662, 1.4694, 1.5455). Still open: an L2 estimate that
  uses the circuit. Not re-claimed: the pool is already at 8.
- [REVIEW] `bc-d6b0a7e7-58c5-5e29-9a6e-5ae361d21b33` recorded `approved` on
  `decoration_energy_eq_linearForm` (3 dispatches / 3 actions). Node is
  `blocked`. Child `decorationSign_eq_neg_world_mul_linear` released: one real
  equality at a single cell, no sum and no `Δ`. Replaying
  `signMatrix_rowColumn_invariant` in the glue is acceptable because that
  proved lemma is not in this header; the replay is a local `have`, not a
  second child.
- [DISPATCH] `bc-e44f981f-2fd3-5ca2-9a96-25eeb6b6d174` → `decorationSign_eq_neg_world_mul_linear`, phase `informal`
  (dispatch #1). Pool at 8. `bottomBit_rowEnergy` still waits in informal.
- [RETURN] `bc-eb98f6b2-ecb9-5efc-8271-7f7414af8785` recorded `planned` on
  `u64_shiftedField_getLsbD` (1 dispatch / 1 action). Phase is `formal`. No
  child: `getLsbD_shiftLeft` and `getLsbD_ofNat` reduce the bit, and the three
  comparisons with `[shift, shift + width)` are direct. A 15,552-point check
  matched; dropping either hypothesis mismatches.
- [DISPATCH] `bc-a20b46bb-8058-5442-9c0a-434c2730233f` → `u64_shiftedField_getLsbD`, phase `formal`, role
  `lemma-proof-worker` (dispatch #2). Prove the three cases inline. Pool at 8.
- [RETURN] `bc-e8f21934-49be-50c1-95ab-9d057cfb3deb` recorded `planned` on
  `u64_lowMask_getLsbD_ge` (1 dispatch / 1 action). Phase is `formal`. No
  child: for `n < 64`, `(1#64 <<< n) - 1#64` is `2^n - 1`, so bit `i ≥ n` is
  false after the AND, including `i ≥ 64`. Route is `toNat_sub_of_le`,
  `getLsbD_and`, and `testBit_two_pow_sub_one`. Inspect showed 6 claims, so
  two slots were open. `rowDiffEnergy_zero` was already in formal with no
  `[LEMMA]` (xor-with-zero is a rewrite inside the one sum). The informal
  return arrived after that claim: `bc-233c271d-9215-555b-8dfb-66acfca923a1`
  recorded `planned` (dispatch #3 / 1 action). `finXor h 0 = h`, each square
  is `1`, the inner sum is `2^q`, and the outer sum is `↑(2^p) * ↑(2^q)^2`.
  The formal prover already holds the node. No second dispatch. Pool stays at 8.
- [DISPATCH] `bc-976780e3-cd35-5910-8d06-874a104c5f18` → `u64_lowMask_getLsbD_ge`, phase `formal` (dispatch #2).
- [DISPATCH] `bc-270cfe17-ca7b-594d-b640-35a2a26fda86` → `rowDiffEnergy_zero`, phase `formal` (dispatch #4).
  Pool back at 8. `bottomBit_rowEnergy` still waits in informal.
- [RETURN] `bc-e2bdf2bd-34f4-503a-9c89-ac783670ce1c` recorded `failed` on
  `higherBit_rowEnergy` (1 dispatch / 1 action). Phase returned to `informal`.
  Target not refuted: scanned `8×8` windows stay at most `1.53 mn`, under `7`.
  Closed: a uniform per-row bound of `7n` (witness `k=43`, `hBits=lBits=8`,
  `j=49`, `chunkX=2^43`, `chunkZ=2^44`, `Δ=236`, row `h=12` squares one column
  sum to `26.27 n` while the total on that `Δ` is `1.31 mn`); Cauchy–Schwarz
  across `N` column blocks multiplies the constant by `N`; for both-odd chunks
  and `r≥2` the carry contains `a1·b1`, so the sign does not factor through
  the proved row/column invariance. Still open: a joint bound on
  `∑_h (∑_l D)^2` with the row sum outside the absolute value. Not re-claimed
  this turn.
- [DISPATCH] `bc-aaf1f51f-5ff3-53fd-b790-8f63e0439c8f` → `rowDiffEnergy_sum_eq_rowInner`, phase `formal`
  (dispatch #2). No `[LEMMA]`: reindex `Δ ↦ finXor h Δ` without expanding the
  square. Pool at 8. Waiting in informal: `higherBit_rowEnergy`,
  `bottomBit_rowEnergy`.
- [RETURN] `bc-567df7f9-5382-5a9a-9463-64b5891faa28` recorded `planned` on
  `shiftLeft_mul` (1 dispatch / 1 action). Phase is `formal`. No child:
  `(x <<< n) * y = (x * y) <<< n` is right-multiplication by
  `BitVec.twoPow w n`. Four rewrites: `shiftLeft_eq_mul_twoPow`, `mul_comm`,
  `mul_assoc`, `twoPow_mul_eq_shiftLeft`. `mul_right_comm` is the same
  identity, but `CommSemigroup (BitVec w)` does not synthesize here.
- [DISPATCH] `bc-48c6abe4-be88-593b-b6d9-515cdf33e242` → `shiftLeft_mul`, phase `formal` (dispatch #2). Pool at 8.
- [RETURN] `bc-a20b46bb-8058-5442-9c0a-434c2730233f` recorded `submit` with an
  empty subgoal block on `u64_shiftedField_getLsbD` (2 dispatches / 2 actions).
  Status `formal_proved`. `getLsbD_shiftLeft` and `getLsbD_ofNat` reduce bit
  `j`; the three positions against `[shift, shift + width)` are in the body,
  and `Nat.testBit_lt_two_pow` kills the bit past the field.
- [RESOLVED] Inspect now counts 9 `formal_proved`. Both children of
  `splitWorldSeed_bit_splits` are proved, so that parent and
  `reducedChunk_one_odd` resolve mathematically. Their stored phase is still
  `blocked`; no proof was submitted on their behalf. `shiftLeft_mul` is also
  proved in the graph. `linearForm_highBit_shift` stays sketched until
  `ushiftRight_shiftLeft_of_le_ctz` finishes. No further unclaimed node.
- [DISPATCH] `bc-d7656bd4-d487-56a7-8bad-29eaff8bd323` → `oddPair_bit1_eq_bit33`, phase `formal` (dispatch #3).
  Glue only: children `signExtend32_toNat_mod` and `shiftLeft32_add_toNat_mod`.
- [DISPATCH] `bc-d284c1d5-1e9f-5a9b-a45b-cb31edbc560f` → `bottomBit_rowEnergy`, phase `informal` (dispatch #2).
  Previous algebraic and block routes stay closed.
- [DISPATCH] `bc-e55b26d7-47ff-5056-be59-61fd4ea02bf1` → `higherBit_rowEnergy`, phase `informal` (dispatch #2).
  Previous per-row, block, and carry-factor routes stay closed. Pool at 7.
- [RETURN] `bc-9541804e-23e8-5a77-bede-04a4bee9bcce` recorded `submit` with an
  empty subgoal block on `rectangleForm_eq_rowInner`. Status `formal_proved`.
  `pow_two`, `Finset.sum_mul_sum`, and `mul_mul_mul_comm` write both sides as
  the same four-factor sum; `Fintype.sum_prod_type` and `Finset.sum_comm` turn
  the column Gram into the row-inner double sum. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`. Parent `rowGram_xor_decomposition` stays
  blocked until `rowDiffEnergy_zero` and `rowDiffEnergy_sum_eq_rowInner`.
- [RETURN] `bc-976780e3-cd35-5910-8d06-874a104c5f18` recorded `submit` with an
  empty subgoal block on `u64_lowMask_getLsbD_ge`. Status `formal_proved`.
  For `n < 64`, `(1#64 <<< n) - 1#64` is `2^n - 1`; `testBit_two_pow_sub_one`
  kills bit `i ≥ n`, and `getLsbD_and` keeps it false. The non-wrapping step
  is `toNat_sub_of_le`. Same three axioms. Parent `splitWorldSeed_bit_splits`
  was already mathematically proved.
- [RETURN] `bc-48c6abe4-be88-593b-b6d9-515cdf33e242` recorded `submit` with an
  empty subgoal block on `shiftLeft_mul`. Status `formal_proved`. Four
  rewrites: `shiftLeft_eq_mul_twoPow`, `mul_comm`, `mul_assoc`,
  `twoPow_mul_eq_shiftLeft`. `mul_right_comm` not used. Same three axioms.
  Parent `linearForm_highBit_shift` stays blocked on the trailing-zero child.
- [RETURN] `bc-db315b6a-c01d-5c5c-9a26-e6a216f71e08` recorded `planned` on
  `ushiftRight_shiftLeft_of_le_ctz` (1 dispatch / 1 action). Phase is
  `formal`. No child: `k ≤ ctz` makes `2^k` divide `x.toNat`, and the shift
  round-trip reduces modulo `2^w`.
- [DISPATCH] `bc-8f8eebbf-0773-57f5-b588-ffe04b16d505` → `ushiftRight_shiftLeft_of_le_ctz`, phase `formal`
  (dispatch #2). Prove the rewrite chain inline. No other node was free.
  Pool at 7.
- [RETURN] `bc-aaf1f51f-5ff3-53fd-b790-8f63e0439c8f` recorded `submit` with an
  empty subgoal block on `rowDiffEnergy_sum_eq_rowInner` (2 dispatches /
  2 actions). Status `formal_proved`. `Finset.sum_comm` moves `Δ` outward;
  `Δ ↦ finXor h Δ` is an involution, so `Fintype.sum_bijective` renames it to
  the second row. The square is not expanded. Cancellation is
  `ofFin_toFin`, `(xor_assoc x x y).symm`, `xor_self`, and `zero_xor`, with
  the summed row kept on the left. Parent `rowGram_xor_decomposition` stays
  blocked on `rowDiffEnergy_zero`, which is still in formal. No unclaimed
  node. Held: `bottomBit_rowEnergy`, `decorationSign_eq_neg_world_mul_linear`,
  `higherBit_rowEnergy`, `oddPair_bit1_eq_bit33`, `rowDiffEnergy_zero`,
  `ushiftRight_shiftLeft_of_le_ctz`. Inspect counts 10 proved.
- [RETURN] `bc-8f8eebbf-0773-57f5-b588-ffe04b16d505` recorded `submit` with an
  empty subgoal block on `ushiftRight_shiftLeft_of_le_ctz` (2 dispatches /
  2 actions). Status `formal_proved`. `k ≤ ctz` makes `x.setWidth k = 0#k`,
  so `2^k` divides `x.toNat`. The round-trip is division by `2^k` followed by
  multiplication by `2^k`, and reduction modulo `2^w` is the identity because
  `x.toNat < 2^w`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- [RESOLVED] Both children of `linearForm_highBit_shift` are proved, so the
  parent is mathematically `formal_proved`. Its stored phase is still
  `blocked`. No proof was submitted on its behalf. The graph also shows
  `rowDiffEnergy_zero` proved and `rowGram_xor_decomposition` mathematically
  proved from its three children. Inspect counts 14 proved. Two nodes remain
  sketched: `decoration_energy_eq_linearForm` and the root.
- [DISPATCH] `bc-5c33d830-ca36-554a-93f2-f956ff835a3b` → `decorationSign_eq_neg_world_mul_linear`, phase
  `formal` (dispatch #2). No `[LEMMA]`: one cell equality, four-row boolean
  table. `native_decide` allowed on that table only. Still held in planning
  or glue: `bottomBit_rowEnergy`, `higherBit_rowEnergy`,
  `oddPair_bit1_eq_bit33`.
- [RETURN] `bc-270cfe17-ca7b-594d-b640-35a2a26fda86` recorded `submit` with an
  empty subgoal block on `rowDiffEnergy_zero` (4 dispatches / 2 actions).
  Status `formal_proved`. At difference `0`, xor with zero is the identity, so
  each summand is `S h l * S h l`, rewritten to `1`. The inner sum is
  `(2 : ℝ) ^ q` and the outer sum is `(2 : ℝ) ^ p * ((2 : ℝ) ^ q) ^ 2`.
  `↑(2 ^ q)` elaborates as the real power, while `nsmul_eq_mul` produces
  `Nat.cast (2 ^ q)`; `Nat.cast_pow` and `Nat.cast_two` identify them. The
  square stays on the inner sum. Same three axioms. This is the return for
  the node already counted in the Gram resolution.
- [RETURN] `bc-e44f981f-2fd3-5ca2-9a96-25eeb6b6d174` recorded `planned` on
  `decorationSign_eq_neg_world_mul_linear` (1 dispatch / 1 action). Phase
  `formal`, no child. Bit `j` of the decoration seed is the xor of the
  linear-form bit and the world bit; `bitSign` turns that xor into a product
  whose minus sits on the world factor. `decorationOddPair` matches the pair
  inside `decorationSeed` because `||| 1` does not touch the generator state.
  `hshift` replaces the linear bit. `signMatrix_rowColumn_invariant` is not
  used. The formal prover already holds the node. No second dispatch. Still
  held: `bottomBit_rowEnergy`, `decorationSign_eq_neg_world_mul_linear`,
  `higherBit_rowEnergy`, `oddPair_bit1_eq_bit33`.
- [PAUSE] Released `higherBit_rowEnergy` and `bottomBit_rowEnergy`. No new
  planner or prover on either. The prove loop waits until this assembly lands.
- [ASSEMBLE] Copied the 14 `formal_proved` nodes into
  `Minecraft/Decoration/ColumnGram.lean`, including glue for
  `reducedChunk_one_odd`, `splitWorldSeed_bit_splits`,
  `linearForm_highBit_shift`, and `rowGram_xor_decomposition`. Those four
  parents were moved off `blocked` with `children_done`. `splitWorldSeed` is
  `@[expose]` so the bit-split glue can unfold it across modules.
  `Conjectures.lean` imports the file and still has one `sorry`, on
  `decorationSeedBitMatrix_columnGram_bound`. `lake build` succeeded
  (6233 jobs). The only sorry warning is that declaration.
- [RETURN] `bc-5c33d830-ca36-554a-93f2-f956ff835a3b` recorded `submit` with an
  empty subgoal block on `decorationSign_eq_neg_world_mul_linear`. Status
  `formal_proved`. Bit `j` is the xor of the linear bit and the world bit;
  the four rows give `bitSign (b1 ^^ b2) = -(bitSign b1 * bitSign b2)`.
  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- [RESOLVED] `decoration_energy_eq_linearForm` is mathematically proved from
  that child and was moved off `blocked` with `children_done`. Both theorems
  are now in `ColumnGram.lean`. `decorationSeedBitMatrix` is `@[expose]` so
  the cell proof can simp it. `lake build` succeeded again. The only sorry
  warning is still `Conjectures.lean:11`.
- [RETURN] `bc-d7656bd4-d487-56a7-8bad-29eaff8bd323` recorded a decomposition of
  `oddPair_bit1_eq_bit33`. Phase `review`. Children: `signExtend32_toNat_mod`
  and `shiftLeft32_add_toNat_mod`. Neither is proved in the parent.
- [DISPATCH] `bc-c90d70a2-f9cf-52ce-953c-7d14eab63561` → `oddPair_bit1_eq_bit33`, phase `review` (dispatch #4).
  `higherBit_rowEnergy` and `bottomBit_rowEnergy` stay unclaimed.
- [RETURN] `bc-d284c1d5-1e9f-5a9b-a45b-cb31edbc560f` recorded `failed` on
  `bottomBit_rowEnergy` (2 dispatches / 2 actions). Phase is `informal`. The
  target was not refuted. Newly closed: a linear-plus-carry split of bit 33
  (no seed-column direction makes the row-difference derivative constant;
  mixed-second-derivative densities `108/256`–`147/256` on bits 44–62; on a
  16-bit column window both 8-bit halves have all 28 second differences
  nonzero) and a 9-bit column split into two 8-bit slices (cross term
  positive: `k=42`, `hBits=8`, `lBits=9`, `Δ=128`, `E=145224 > E0+E1=140504`,
  while `E/(mn)=1.108`). Still open: an L2 estimate that keeps the row sum
  outside the absolute value. `claim_next` assigned the node twice; both
  claims were released. It stays idle, as does `higherBit_rowEnergy`.
- [PAUSE] Confirmed both energy nodes are unclaimed. `claim_next` will not
  be used while it only returns them. The odd-pair review remains the only
  held node; its children wait on that review.
- [REVIEW] `bc-c90d70a2-f9cf-52ce-953c-7d14eab63561` recorded `approved` on
  `oddPair_bit1_eq_bit33`. Node is `blocked`. Both children are strictly
  easier: `signExtend32_toNat_mod` is one 32-bit word and one modulus, and
  `shiftLeft32_add_toNat_mod` is a shift by 32 vanishing modulo `2^32`. The
  glue uses each in the rewrite from bit 1 of `pack` to bit 33, then finishes
  the OR and the four `next64` steps inline.
- [DISPATCH] `bc-4017afe4-1755-5f28-aefa-a13f8c8ee355` → `decorationSeedBitMatrix_columnGram_bound`, phase
  `review` (dispatch #7). Stall patrol. The scheduler held the subtree, so the
  odd-pair children were not claimable. Reviewer is told the only stall is
  the two paused energy nodes and not to retire the root split because of
  them. `higherBit_rowEnergy` and `bottomBit_rowEnergy` were not claimed.
- [RETURN] `bc-e55b26d7-47ff-5056-be59-61fd4ea02bf1` recorded `failed` on
  `higherBit_rowEnergy` (2 dispatches / 2 actions). Phase is `informal` and
  the claim is released. Target not refuted. On `k=43`, `hBits=lBits=8`,
  `j=49`, `chunkX=2^43`, `chunkZ=2^44`, `Δ=236`, signed energy is `1.31 mn`
  but `∑|Φ| = 18.88 mn`, and the largest off-diagonal `|Φ|` is `100`, above
  both `√m = 16` and the triangle-inequality cap `6.02`. The eight weight-1
  energies sum to `7.705 mn`. Still open: a signed bound on `∑ Φ` that keeps
  the cancellation between column pairs. Not re-claimed. `bottomBit_rowEnergy`
  stays idle too.
- [PAUSE] Hard stop confirmed. Neither `higherBit_rowEnergy` nor
  `bottomBit_rowEnergy` is held, and `claim_next` will not be used to pick
  them. The only held node is the root stall review
  `decorationSeedBitMatrix_columnGram_bound`. Odd-pair children wait on that
  review.
- [REVIEW] `bc-4017afe4-1755-5f28-aefa-a13f8c8ee355` recorded `approved` on
  `decorationSeedBitMatrix_columnGram_bound` (dispatch #7). Node is `blocked`.
  Stall patrol: the split matches the blueprint, the glue uses all ten
  children, and eight are proved or carry the approved odd-pair split. The
  only stalled children are the two paused energy bounds. Pausing them is not
  a defect in the root split.
- [DISPATCH] `bc-faf81d3f-ce09-595f-9117-2f0492e73eff` → `signExtend32_toNat_mod`, phase `informal` (dispatch #1).
- [DISPATCH] `bc-b4599912-eb83-5d0a-9224-b98177b2179d` → `shiftLeft32_add_toNat_mod`, phase `informal`
  (dispatch #1). No further claim: the next scheduler node would be a paused
  energy bound.
- [STOP] Dispatch loop stopped. No new claims. The two modulus planners are
  still in informal with no action recorded, so nothing further could be
  landed this turn. Their claims stay held.
  `higherBit_rowEnergy` and `bottomBit_rowEnergy` stay unclaimed.
- [RETURN] `bc-faf81d3f-ce09-595f-9117-2f0492e73eff` recorded `planned` on
  `signExtend32_toNat_mod` (1 dispatch / 1 action). Phase is `formal`, no
  child. `toNat_signExtend` adds `0` or `2^64 - 2^32`, both multiples of
  `2^32`, so the residue is `x.toNat`. Not re-claimed: the dispatch loop is
  stopped. `shiftLeft32_add_toNat_mod` is still held in informal.
- [RETURN] `bc-b4599912-eb83-5d0a-9224-b98177b2179d` recorded `planned` on
  `shiftLeft32_add_toNat_mod` (1 dispatch / 1 action). Phase is `formal`, no
  child. A left shift by 32 is multiplication by `2^32`, so it is `0` modulo
  `2^32`, and the extra `BitVec` reduction modulo `2^64` does not change that
  residue. Route: `toNat_add`, `toNat_shiftLeft`, `mod_mod_of_dvd`. Not
  re-claimed. Nothing is held. The two energy bounds stay unclaimed.
- [RESUME] Resumed work on `decorationSeedBitMatrix_columnGram_bound`. The request is to
  prove the conjecture, and if a remaining subgoal stalls, to look for a concrete minimal
  witness that the final rectangle inequality fails. A candidate must be checked against
  `decorationSeedBitMatrix` before calling the statement false.
- [DISPATCH] `1a4f9134-0032-4b0d-a59f-0b7d8c91d784` → `signExtend32_toNat_mod`, phase `formal`, role `lemma_proof_worker` (dispatch #2).
- [DISPATCH] `18b35429-c4e2-4552-880d-8dc65bf9c0c2` → `shiftLeft32_add_toNat_mod`, phase `formal`, role `lemma_proof_worker` (dispatch #2).
- [DISPATCH] `6c3bf078-1ae8-4fcd-834b-b00852126c63` → `bottomBit_rowEnergy`, phase `informal`, role `lemma_informal_prover` (dispatch #5).
- [DISPATCH] `e86c6512-486f-4c44-b0da-7956eb831e60` → `higherBit_rowEnergy`, phase `informal`, role `lemma_informal_prover` (dispatch #3).
- [RETURN] `18b35429-c4e2-4552-880d-8dc65bf9c0c2` recorded `submit` with an empty subgoal block on `shiftLeft32_add_toNat_mod`. Status `formal_proved` (axioms: `propext`).
- [RETURN] `1a4f9134-0032-4b0d-a59f-0b7d8c91d784` recorded `submit` with an empty subgoal block on `signExtend32_toNat_mod`. Status `formal_proved` (axioms: `propext`, `Classical.choice`, `Quot.sound`). Parent `oddPair_bit1_eq_bit33` now has both children proved.
- [RETURN] `6c3bf078-1ae8-4fcd-834b-b00852126c63` recorded `failed` on `bottomBit_rowEnergy` (claim released, returns to `informal`). Closed Weyl triangle-inequality expansion, column Walsh–Hadamard Parseval, and row-halving; adversarial/edge-case scan found no counterexample (max `E_Δ/(mn) = 1.7500` across 84,915 instances).
- [RETURN] `e86c6512-486f-4c44-b0da-7956eb831e60` recorded `failed` on `higherBit_rowEnergy` (claim released, returns to `informal`). Closed row Walsh-Hadamard uniform bound (Route F) and column/2D Walsh triangle inequality (Route G); adversarial scans found no counterexample (`max E_Δ/(mn) = 1.5345`).
- [DISPATCH] `9e4d6149-400d-43d9-a8dc-8014bb444285` → `bottomBit_rowEnergy`, phase `informal`, role `lemma_informal_prover` (dispatch #6).
- [DISPATCH] `7a1fccfc-b53d-49a5-9d9f-f7165295d8c2` → `higherBit_rowEnergy`, phase `informal`, role `lemma_informal_prover` (dispatch #4).
- [CRASH_RECOVERY: bottomBit_rowEnergy] Worker `9e4d6149-400d-43d9-a8dc-8014bb444285` terminated with `RESOURCE_EXHAUSTED (code 429): Individual quota reached`. Claim released.
- [CRASH_RECOVERY: higherBit_rowEnergy] Worker `7a1fccfc-b53d-49a5-9d9f-f7165295d8c2` terminated with `RESOURCE_EXHAUSTED (code 429): Individual quota reached`. Claim released. Run paused cleanly with 0 stranded claims due to host subagent quota exhaustion (49h reset).
- [LIBRARY] `signExtend32_toNat_mod`, `shiftLeft32_add_toNat_mod`, and the
  `oddPair_bit1_eq_bit33` glue are in `Minecraft/Decoration/ColumnGram.lean`.
  `nextLongJ` is `@[expose]`. `lake build Minecraft.Decoration.Conjectures` succeeds;
  the only `sorry` is still `decorationSeedBitMatrix_columnGram_bound`.
  `oddPair_bit1_eq_bit33` moved off `blocked` via `children_done`.
- [SCAN] 408 legal windows, smallest first (`hBits = lBits = 8`, `k = 43`, `j = 48..63`,
  five chunk pairs including `chunkZ = 0`, five low-bit patterns, plus `8×9` and `9×8`
  at `k = 42`). No case has `T > 7mn(m+n)`. Worst ratio `T/bound = 0.144457`
  (`T/random = 1.0112`) at `hBits = lBits = 8`, `k = 43`, `j = 61`,
  `lowBits = 2^48 - 1`, `chunkX = 2^43`, `chunkZ = 2^44`, with 32849 ones out of 65536.
  Lean `#eval` matches that window's world seed and bits `(h,l) = (0,0)`, `(0,2)`, `(12,7)`.
  Not a counterexample. The two energy nodes stay unproved and unclaimed.
