# Blueprint: decorationSeed_forward_circuit
Revision: 3

## 1. Statement
For all `chunkX chunkZ : u64`, there is a circuit `c : LUTCircuit 64 64` with `c.program.cost affineLUTCost ≤ 31000` such that, for every `w : u64`,
`bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) = decorationSeed w chunkX chunkZ`.
This is the formal signature unchanged.

Calibration: this is a hardware-textbook exercise (ripple-carry adders, constant multipliers, XOR-shift stages), only large. It has no cryptanalytic or probabilistic content. It breaks into four separable claims, an adder, a constant multiplier, `xSetSeed` and one `nextLongJ` step, plus composition and lifting.

## 2. Strategy
Build the circuit in `Cslib.Circuits.Synthesis gf2Interp`. There, intermediate wires are functions, shared for free through `Synthesis.comp` and `Synthesis.mono` / `Synthesis.of_subset`. Each arithmetic module takes the modules it uses as explicit hypotheses, so `[s1]`–`[s4]` are independent. Extract a `Gf2Circuit` with `exists_circuit_outputs`, then lift every `Gf2Op` to `AffineLUTOp.gate op`, which costs 1 and has the same semantics. The difficulty is distributed: no step is a crux.

## 3. Proof

Definitions for `-- [START_DEFINITIONS]`:
- `bvBits (v : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) := Set.range fun i : Fin w => fun x => (v x).getLsbD i.val`.
- `addCost w := if w = 0 then 0 else if w = 1 then 1 else 5*w - 6`.
- `mulLoopCost w 0 := 0`, `mulLoopCost w (k+1) := mulLoopCost w k + addCost (w - 3*k)`.
- `mulConstCost w := addCost (w-1) + 2*addCost (w-2) + mulLoopCost w ((w+2)/3)`.

Values used below: `addCost 32 = 154`, `addCost 60 = 294`, `addCost 64 = 314`, `mulConstCost 64 = 4362` and `mulConstCost 60 = 3887`, by `norm_num` or small inductions. `addCost` is monotone. One-gate lemmas for constant, XOR and AND come from `Synthesis.gate`. `synthesis_xorVec` builds `bvBits (a ^^^ b)` from `bvBits a`, `bvBits b` at cost `w` via `Synthesis.family`. Constant vectors, shifts, rotations and concatenations are zero-cost membership facts (`BitVec.getLsbD_shiftLeft`, `getLsbD_rotateLeft`).

1. [s1] [LEMMA] synthesis_bvAdd : for all `n w s u v`, if `bvBits u ⊆ s` and `bvBits v ⊆ s`, then `Synthesis gf2Interp s (bvBits fun x => u x + v x) (addCost w)`.

   Relate addition to `BitVec.getLsbD_add` and `BitVec.carry_succ`, with `carry 0 = false`. `w = 0` is `Synthesis.of_subset`, and `w = 1` is one XOR. A full adder on `a, b, c ∈ s'` costs 5: `t = a ^^ c`, `p = b ^^ c`, `sum = t ^^ b`, `and = t && p`, `carry = c ^^ and`. Prove its Boolean equations by `cases` on the three inputs, and drop temporaries with `Synthesis.comp` and `Synthesis.mono`. For `w ≥ 2`, induct on `k` with `1 ≤ k < w`, using the invariant `Synthesis gf2Interp s (sumBitsBelow k ∪ {carry k}) (5*k - 3)`. The base `k = 1` is a half adder (2 gates), and each step adds one full adder. The top bit takes two XORs, for a total of `(5*(w-1) - 3) + 2 = 5*w - 6`.

2. [s2] [LEMMA] synthesis_bvMulConst : given an adder hypothesis `hAdd` of the same shape as `[s1]` at cost `addCost`, `bvBits v ⊆ s` and the zero function in `s`, `Synthesis gf2Interp s (bvBits fun x => v x * c) (mulConstCost w)`.

   - **Shifted addition** `acc + (term <<< sh)`. If `w ≤ sh`, the shifted term is zero, at cost `0`. Otherwise let `r = w - sh`: only bits `sh..w-1` change. Apply `hAdd` at width `r` to `acc.extractLsb' sh r` and `term.truncate r`, then reassemble the low and high bits (`BitVec.eq_of_getLsbD_eq`, `Nat.testBit_two_pow_mul_add`, `Nat.testBit_mod_two_pow`). This costs `addCost (w - sh)`.
   - **Precompute** `x = v`, `x3 = v + (v <<< 1)`, `x5 = v + (v <<< 2)` and `x7 = x3 + (v <<< 2)`, at cost `addCost (w-1) + 2*addCost (w-2)`, and keep all four available.
   - **One digit** `d < 8`: `acc + ofNat w (d * 2^j) * v` costs at most `addCost (w - j)`. Split on `d = 0..7`; each case adds a shifted multiple of `1x`, `3x`, `5x` or `7x`.
   - **Windows:** let `partialC k = ofNat w (c.toNat % 2^(3k))`, and induct on `k` using `c.toNat % 2^(3(k+1)) = c.toNat % 2^(3k) + d * 2^(3k)` with `d = (c.toNat / 2^(3k)) % 8`. At `m = (w+2)/3` we have `w ≤ 3m`, so `partialC m = c`.

3. [s3] [LEMMA] synthesis_xSetSeed : given `bvBits w ⊆ s`, the zero and true functions in `s`, and abstract 64-bit addition (cost 314) and multiplication by a constant (cost 4362), both halves of `xSetSeed (w x)` can be synthesized at total cost 18210.

   A 64-bit XOR costs 64; constants and right shifts are free. `mix64` costs `64 + 4362 + 64 + 4362 + 64 = 8916`: three XOR-shift stages and two constant multiplications. The full sequence is `s_var = w ^^^ kSilver` (64), `lo = mix64 s_var` (8916), `s_gold = s_var + kGolden` (314) and `hi = mix64 s_gold` (8916), total 18210. Keep `lo` available through `Synthesis.comp`.

4. [s4] [LEMMA] synthesis_nextLongJ_step : given `bvBits lo ⊆ s`, `bvBits hi ⊆ s`, zero in `s`, and adders of widths 64 and 32 at costs 314 and 154, the output and next state of `nextLongJ (lo, hi)` can be synthesized at cost 1794.

   One `next64` costs 820: two 64-bit additions and three 64-bit XOR stages, with rotations and left shifts free. Run it twice. The combine step uses the identity `(hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = (hi32 + signMask) ++ lo32`, where `signMask` is all ones if `lo32.getLsbD 31` and zero otherwise. Prove it by `BitVec.eq_of_getLsbD_eq` or `toNat` arithmetic with `omega`. That leaves one 32-bit addition (154), for a total of `820 + 820 + 154 = 1794`.

5. [s5] [ELEM] Compose `[s1]`–`[s4]` into a synthesis of the 64 output bits of `decorationSeed w chunkX chunkZ` from the inputs, at cost 29932.

   Take `wFn x = bvOfFn x`. Chain `xSetSeed` (18210), two `nextLongJ` steps (1794 each), two 60-bit products (3887 each) and a 60-bit sum (294). Forcing `||| 1` on `a` and `b` is a free rewrite using the constant `true`. Use the identity `16*cx*a + 16*cz*b = (a.truncate 60 * cx.truncate 60 + b.truncate 60 * cz.truncate 60) ++ 0#4`, proved by `BitVec.eq_of_toNat_eq`. Finish with one 64-bit XOR against `wFn` (64) and two constant wires (2), for `2 + 18210 + 2·1794 + 2·3887 + 294 + 64 = 29932`. `Synthesis.mono` trims the result set to exactly the 64 output bits.

6. [s6] [CITE] Cslib.Circuits.Synthesis.exists_circuit_outputs : from `Synthesis I (inputs n) (Set.range f) cost` with `f : Fin m → (Fin n → U) → U`, obtain `c : Circuit σ n m` with `c.Computes I (fun x j => f j x)` and `c.size ≤ cost`.

   Apply it to `[s5]` to get `d : Gf2Circuit 64 64` with `d.size ≤ 29932`. Define a local `liftGf2Program` (avoid global name collisions) recursively on `Program gf2Sig n g`, mapping each line to `.gate l.op` on the same wires. By induction: its `affineLUTCost` is `g`, since each lifted gate costs 1 (`Program.cost_gate`); and evaluation is unchanged, since `affineLUTInterp (.gate op)` is `gf2Interp op`. Set `c := ⟨liftGf2Program d.program, d.outputs⟩`, which costs `≤ 29932 ≤ 31000`. For evaluation, let `x i = w.getLsbD i.val`, prove `bvOfFn x = w` by `BitVec.eq_of_getLsbD_eq` and `getLsbD_bvOfFn`, and extend the output-bit equality the same way.

## 4. Supporting Evidence & Positive Test Cases
`scratch/verify_forward_circuit.py`, an executable model of the construction:

| Check | Result |
|---|---|
| `addCost w`, `w = 0..5` | 0, 1, 4, 9, 14, 19 (exhaustive over all inputs at each width) |
| radix-8 multiplication, `w = 0..5` | worst case 0, 1, 5, 15, 32, 55, equal to the analytic bound (exhaustive) |
| sign-extension combine | 154 gates; 64/64 boundary pairs match |
| `mulConstCost 64`, `mulConstCost 60` | 4362, 3887; `kMix1` uses 4233 and `kMix2` 3969 |
| full 64-bit circuit, 9 coordinate patterns × 40 seeds | every output matches the reference; 22,828–28,888 gates, all below 29,932 |

## 5. Adversarial Refutation & Falsification Attempts
- **Widths 0, 1, 2:** `addCost` is a special case at `w ≤ 1`, and `5w − 6` is only valid from `w = 2`. Checked exhaustively; this is why `[s1]` splits on `w`.
- **Worst-case multiplier:** the all-ones constant attains the analytic bound exactly (4362 at width 64, 3887 at width 60), so the bound is tight and is not an artifact of a lucky constant.
- **Sign-extension wraparound:** `lo32` with bit 31 set changes the upper half. All 64 boundary pairs agree with the identity in `[s4]`.
- **Degenerate coordinates:** `chunkX = chunkZ = 0`, a single unit coordinate, `2^60`, and the MSB boundary all match. Coordinate bits at 60 and above vanish in the `++ 0#4` identity, which is why the multipliers run at width 60.
- No counterexample found.

## 6. Freshness & Anti-Recycling Audit
This is the first plan for this node. No subgoal recycles a failed or retired attempt, and no step cites an unproved sibling. `[s1]`–`[s4]` are fresh and pass their dependencies as hypotheses.

## 7. Open Risks
- `[s6]`'s induction depends on the exact equations of `Program.cost_gate` and `Program.eval` for lifted lines. If they differ, the cost and evaluation inductions need local restatements.
- `xSetSeed` and `nextLongJ` must unfold from `Minecraft.Reference`. Under a `module` header that hides them, `[s3]` and `[s4]` need `import all Minecraft.Reference` or public equation lemmas.
- Do not evaluate the 30,000-gate circuit with `decide`; prove everything compositionally.

## Out-of-band notes (not written by a LEAP agent)
- Rewritten by hand on 2026-12-23 from the hand-written Revision 2 into the LEAP blueprint format. Step ids and proofs are unchanged. The Section 1 calibration, Section 5, Section 6 and the table in Section 4 were filled in from the script output.
- All Cslib names cited here exist in `.lake/packages/cslib/Cslib/Computability/Circuit/Synthesis.lean`: `Synthesis.of_subset`, `mono`, `comp`, `gate`, `family` and `exists_circuit_outputs`.
