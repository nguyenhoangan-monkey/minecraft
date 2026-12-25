# Blueprint: card58_regimeA_impossible
Revision: 1

## 1. Statement

Let `obs : u64 → u64` satisfy `DecObsProps obs`, `rs : List ℕ`, `D := digitWidth rs`, and
`c : Gf2Circuit (64 + D) 64` (gates `const b` / `xor` / `and`; input wires `0..63` are the obs bits
`o_i(w) := (obs w).getLsbD i`, input wires `64..64+D-1` are the guess bits `digitBits rs g j`). Assume

* `hinv : CircuitInverts obs rs c` — for every `w` some guess `g` makes the circuit output exactly `w`;
* `hinj` — `c.outputs` injective;
* `hguessD : |S_guess c| = D`;
* `hobsSet : S_obs c = {0,1,2,3,4}`;
* `hGobs : |G_obs c| = 1`, `hGguess : |G_guess c| = 0`, `hGmix : |G_mix c| = 1`, `hSmix : |S_mix c| = 1`.

Goal: `False`. This is exactly the formal target (no deviation). Nothing about `c.size` or `G_const` is used.

Notation. `w_k := w.getLsbD k`. After step s6.1 we fix a witness `g : u64 → Fin rs.prod` and write
`V v w := c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v` for the value of a wire `v` at `w`.
Test words: `twoPow 64 b` (`BitVec.twoPow 64 b`, bit `k` is `decide (b = k)` for `b, k < 64`) and
**B0[:16]** = `BitVec.ofNat 64 r`, `r < 16` (every bit `k ≥ 4` is `false`, since `r < 16 ≤ 2^k`).

**Calibration.** This is the easiest configuration of the parent `mixed_regime_card58_impossible`: the
circuit has exactly one mixed gate and exactly one obs-only gate, so the whole argument is "look at the
unique mixed gate and evaluate at one test word". It is comparable to a short olympiad lemma once the
circuit plumbing is in place; the plumbing (gate decomposition, wire supports, coverage of guess inputs,
reading values off `CircuitInverts`) is where the formal length lives. I expect it to split into
four or five generic/semantic pieces of plumbing plus a purely Boolean closing lemma, with an elementary
assembly; no piece is a "real theorem".

## 2. Strategy

The unique mixed gate `r_mix` is the output wire of the unique mixed output `b` (`b ≥ 5`), so
`V(gate r_mix) w = w_b`. Its two wires: gates feeding it are earlier than `r_mix`, hence not mixed and
not guess-only, hence not guess-using; so the guess dependence must come from a **guess input wire**,
which (coverage: `|S_guess| = D`, `G_guess = ∅`, outputs injective) is literally the output wire of some
guess-only output `m ≥ 5`, `m ≠ b`, hence has value `w_m`. The obs dependence then comes from the other
wire, which is an obs input `o_i` or the unique obs-only gate `r_obs`; the latter is the output wire of
output 4 (output 4 is not an obs input by the proved `obsInput_output_lt_four`), hence has value `w_4`.
So `w_b = w_m op Y` with `Y ∈ {o_i, w_4}`, and each of the three resulting identities dies at one test
word: `and` and `xor`-with-`w_4` at `twoPow 64 b`; `xor`-with-`o_i` on B0[:16] against
`hobs.not_zero_B0_16 i`. The difficulty is **distributed** (no `[CRUX]`): five small independent
children (one already in the graph) and an elementary assembly s6.

Source: this follows and completes step `[s6]` of the parent blueprint
`nodes/mixed_regime_card58_impossible/scratch/blueprint.md`, with two changes: output 4 is handled by the
proved lemma `obsInput_output_lt_four` instead of an `obs_linear_relations` child, and the gate
decomposition is taken from the existing graph node `card57_gf2_gate_cases` instead of a fresh
`Program.lines` lemma. No external literature is involved.

## 3. Proof

### Children (all independent of each other; dispatchable in parallel)

1. [s1] [LEMMA] circuitInverts_trace_values : from `CircuitInverts` one gets a witness function `g` such that each output wire `k` evaluates to `w_k` and each obs input wire `i` evaluates to `o_i(w)`.

   ```lean
   theorem circuitInverts_trace_values (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c) :
       ∃ g : u64 → Fin rs.prod,
         (∀ (k : Fin 64) (w : u64),
           c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) =
             w.getLsbD k.val) ∧
         (∀ (i : Fin 64) (w : u64),
           c.program.trace gf2Interp (inputWires rs (obs w) (g w))
             (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val)
   ```

   *Proof.* `g w := (hinv w).choose`, `hg w := (hinv w).choose_spec :
   BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (g w))) = w`.
   (i) Apply `congrArg (fun bv => bv.getLsbD k.val)` to `hg w`; `BitVec.getLsbD_ofFnLE` with `k.val < 64`
   turns the left side into `c.eval gf2Interp x ⟨k.val, _⟩ = c.eval gf2Interp x k`, and
   `c.eval gf2Interp x k` is definitionally `c.program.trace gf2Interp x (c.outputs k)` (probe: `rfl`
   accepted; also `simp only [Cslib.Circuits.Circuit.eval, Function.comp_apply]` as in `Minecraft/Slop.lean`).
   (ii) `Program.trace_input` gives `x (Fin.castAdd _ i)`, and `inputWires_castAdd` gives
   `(RawBits.toBits (obs w)).getLsbD i`; `RawBits.toBits o = o` for `o : u64` is `rfl` (probe-confirmed).

   *Why easier than the target:* pure unfolding, no case analysis, no `obs` properties.

2. [s2] [LEMMA] guessOnly_outputs_cover_inputs : with no guess-only gate, injective outputs and `|S_guess| = D`, every guess input wire is the output wire of some guess-only output.

   ```lean
   theorem guessOnly_outputs_cover_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs) (hGguess : (G_guess c).card = 0)
       (hguessD : (S_guess c).card = D) :
       ∀ j : Fin D, ∃ m ∈ S_guess c, c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)
   ```

   *Proof.* `G_guess c = ∅` (`Finset.card_eq_zero`). By the proved `wire_class_facts c` (second
   conjunct), each `k ∈ S_guess c` has `c.outputs k = .input (Fin.natAdd 64 j)` for some `j`, the other
   alternative `∃ r ∈ G_guess c, …` being impossible (`Finset.notMem_empty`). Define on `S_guess c`
   `f k hk := Classical.choose (that ∃)`, so `c.outputs k = .input (Fin.natAdd 64 (f k hk))`.
   `f` is injective on `S_guess c`: `f k₁ = f k₂` ⇒ `c.outputs k₁ = c.outputs k₂` ⇒ `k₁ = k₂` (`hinj`).
   Apply `Finset.surj_on_of_inj_on_of_card_le` with `s := S_guess c`, `t := Finset.univ : Finset (Fin D)`
   (maps-to trivial; `t.card = D = s.card` by `Finset.card_univ`, `Fintype.card_fin`, `hguessD`):
   for every `j` there are `k ∈ S_guess c` with `j = f k hk`, hence `c.outputs k = .input (Fin.natAdd 64 j)`.

   *Why easier:* a pigeonhole count on one finset; no semantics.

3. [s3] [LEMMA] card57_gf2_gate_cases : every gate of a GF(2) program is either constant with empty support, or an `xor`/`and` of two earlier wires whose supports union to its support. **Existing graph node (unproved, owned by the card57 branch); taken as a dependency, statement copied verbatim from `get_node_report`.**

   ```lean
   theorem card57_gf2_gate_cases {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
       (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
         ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
       ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
         (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
         ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
           (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
            else (p.trace gf2Interp x v && p.trace gf2Interp x v'))
   ```

   *Proof sketch (for completeness; the node has its own planner).* `trace (.gate r) = eval r` and
   `Program.lines_eval` says the widened line `p.lines r` evaluates to it; `wireSupport` is the trace under
   the support interpretation (`biUnion` of the argument supports). Case on `(p.lines r).op`:
   `const b` — arity 0, support `∅`, value `b`; `xor`/`and` — arity 2, `v := wires 0`, `v' := wires 1`,
   support `= supp v ∪ supp v'` (biUnion over `Fin 2`), value `gf2Interp` unfolded. Earlier-ness by
   induction on `p` with `Program.lines_gate_last` / `lines_gate_castSucc`.

4. [s4] [LEMMA] mixed_gate_wire_split : if neither wire of a pair is a guess-using gate but their supports together use both an obs index and a guess index, then one wire is a guess input and the other is an obs input or an obs-using gate.

   ```lean
   theorem mixed_gate_wire_split {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (v v' : Cslib.Circuits.Wire (64 + D) c.size)
       (hv : ∀ r : Fin c.size, v = Cslib.Circuits.Wire.gate r →
         ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
       (hv' : ∀ r : Fin c.size, v' = Cslib.Circuits.Wire.gate r →
         ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
       (hobsU : ∃ i ∈ c.program.wireSupport v ∪ c.program.wireSupport v', i.val < 64)
       (hguessU : ∃ i ∈ c.program.wireSupport v ∪ c.program.wireSupport v', 64 ≤ i.val) :
       (∃ j : Fin D, v = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) ∧
         ((∃ i : Fin 64, v' = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
          ∃ r : Fin c.size, v' = Cslib.Circuits.Wire.gate r ∧
            wireUsesObs c (Cslib.Circuits.Wire.gate r))) ∨
       (∃ j : Fin D, v' = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) ∧
         ((∃ i : Fin 64, v = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
          ∃ r : Fin c.size, v = Cslib.Circuits.Wire.gate r ∧
            wireUsesObs c (Cslib.Circuits.Wire.gate r)))
   ```

   *Proof.* Obtain `ig ∈ supp v ∪ supp v'` with `64 ≤ ig` and `io ∈ supp v ∪ supp v'` with `io < 64`
   (`Finset.mem_union`). Case `ig ∈ supp v` (the case `ig ∈ supp v'` is the mirror image and gives the right
   disjunct):
   * `v` is not a gate: if `v = .gate r` then `⟨ig, _, _⟩ : wireUsesGuess c (.gate r)`, contradicting `hv r rfl`.
   * So `v = .input idx`, `supp v = {idx}` (`Program.wireSupport_input`), hence `ig = idx`, `64 ≤ idx`.
     Put `j := ⟨idx.val - 64, by omega⟩ : Fin D`; `idx = Fin.natAdd 64 j` by `Fin.ext` (`Fin.natAdd` has value
     `64 + j`; omega). This gives `v = .input (Fin.natAdd 64 j)`.
   * `io ∉ supp v` (it would equal `idx ≥ 64` but `io < 64`), so `io ∈ supp v'`. Case on `v'`:
     `v' = .input idx'`: `io = idx'` so `idx' < 64`, and `idx' = Fin.castAdd D ⟨idx', _⟩` (`Fin.ext`): first
     alternative. `v' = .gate r`: `⟨io, _, _⟩ : wireUsesObs c (.gate r)`: second alternative.

   Toy brute force in §4 (36 configurations, 0 violations).

   *Why easier:* a statement about two wires' supports; no gates are unfolded, no semantics, no `obs`.

5. [s5] [LEMMA] card58A_close : the Boolean identity `w_b = w_m op Y` with `b ≠ m`, `b, m ≥ 5` and `Y` an obs bit or `w_4` is impossible.

   ```lean
   theorem card58A_close (obs : u64 → u64) (hobs : DecObsProps obs)
       (b m : Fin 64) (hb : 5 ≤ b.val) (hm : 5 ≤ m.val) (hbm : b ≠ m)
       (isXor : Bool) (U Y : u64 → Bool)
       (hU : ∀ w : u64, U w = w.getLsbD m.val)
       (hY : (∃ i : Fin 64, ∀ w : u64, Y w = (obs w).getLsbD i.val) ∨
             (∀ w : u64, Y w = w.getLsbD 4))
       (hval : ∀ w : u64, w.getLsbD b.val =
         (if isXor then (U w ^^ Y w) else (U w && Y w))) : False
   ```

   *Proof.* Bit facts: (BF0) `(BitVec.twoPow 64 b).getLsbD k = (decide (b < 64) && decide (b = k))`
   (`BitVec.getLsbD_twoPow`), so at `t := twoPow 64 b`: `t_b = true`, `t_m = false` (`b ≠ m`, compare `.val`),
   `t_4 = false` (`b.val ≥ 5`). (BF1) For `r : Fin 16` and `k ≥ 4`:
   `(BitVec.ofNat 64 r.val).getLsbD k = (decide (k < 64) && r.val.testBit k) = false` by
   `BitVec.getLsbD_ofNat` and `Nat.testBit_lt_two_pow` (`r.val < 16 = 2^4 ≤ 2^k`, `Nat.pow_le_pow_right`).
   Case `isXor`:
   * `isXor = false`: `hval t`: `true = (t_m && Y t) = (false && Y t) = false`. Contradiction.
   * `isXor = true`, `hY = inr h4`: `hval t`: `true = (false ^^ t_4) = (false ^^ false) = false`. Contradiction.
   * `isXor = true`, `hY = inl ⟨i, hi⟩`: obtain `⟨r, hr⟩ := hobs.not_zero_B0_16 i`,
     `hr : (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true`. With `w := BitVec.ofNat 64 r.val`,
     `hval w`: `w_b = (w_m ^^ o_i(w))`; BF1 makes `w_b = false` and `w_m = false` (`b, m ≥ 5 ≥ 4`), so
     `false = (false ^^ true) = true`. Contradiction.

   *Why easier:* a circuit-free, three-leaf Boolean statement closed by one test word per leaf.

### Assembly

6. [s6] [ELEM] Combine s1–s5 with the proved `wire_class_facts` and `obsInput_output_lt_four`.

   Write `D := digitWidth rs`, `x w := inputWires rs (obs w) (g w)`, `V v w := c.program.trace gf2Interp (x w) v`.

   **6.1 Values.** `obtain ⟨g, hout, hobsIn⟩ := circuitInverts_trace_values obs rs c hinv`:
   `hout k w : V (c.outputs k) w = w_k`, `hobsIn i w : V (.input (Fin.castAdd D i)) w = o_i(w)`.
   `obtain ⟨hmixShape, -, hobsShape, -, -, -⟩ := wire_class_facts c`.

   **6.2 Singletons.** `Finset.card_eq_one`: `G_obs c = {r_obs}`, `G_mix c = {r_mix}`, `S_mix c = {b}`;
   `Finset.card_eq_zero`: `G_guess c = ∅`.

   **6.3 Class disjointness facts** (unfold the filters with `Finset.mem_filter`; `S_obs` demands
   `¬wireUsesGuess`, `S_mix` and `S_guess` demand `wireUsesGuess` resp. `¬wireUsesObs`):
   * `b ∉ S_obs c` (it would need `¬wireUsesGuess c (c.outputs b)`, but `b ∈ S_mix c` gives it);
     with `hobsSet`, `b ∉ {0,1,2,3,4}`, hence `5 ≤ b.val` (`simp [Finset.mem_insert, Fin.ext_iff]`, `omega`).
   * For every `m ∈ S_guess c`: `m ∉ S_obs c` (S_guess has `¬wireUsesObs`, S_obs has `wireUsesObs`),
     hence `5 ≤ m.val` likewise.
   * Every gate `r` with `r.val < r_mix.val` is not guess-using (**hNG**): `r ≠ r_mix`; if
     `wireUsesGuess c (.gate r)` then by cases on `wireUsesObs c (.gate r)` either `r ∈ G_mix c = {r_mix}`
     (so `r = r_mix`, contradiction) or `r ∈ G_guess c = ∅` (contradiction).
   * Every gate `r` that uses obs and not guess lies in `G_obs c = {r_obs}`, i.e. `r = r_obs` (**hObsGate**).

   **6.4 The mixed output.** `hmixShape b (by simp [S_mix singleton])` gives `r ∈ G_mix c` with
   `c.outputs b = .gate r`; `r = r_mix`. So `hb : ∀ w, V (.gate r_mix) w = w_b` (from `hout b`).

   **6.5 Output 4.** `(4 : Fin 64) ∈ S_obs c` (`hobsSet`, `decide`/`simp`). `hobsShape 4 _`:
   * `c.outputs 4 = .input (Fin.castAdd D i)`: `obsInput_output_lt_four obs hobs rs c hinv 4
     (Fin.castAdd D i) h (by simp [i.isLt])` (value of `Fin.castAdd D i` is `i.val < 64`) yields
     `(4 : Fin 64).val < 4`, false by `decide`/`omega`.
   * `c.outputs 4 = .gate r` with `r ∈ G_obs c`: `r = r_obs`, so `h4 : ∀ w, V (.gate r_obs) w = w_4`
     (from `hout 4`; `(4 : Fin 64).val = 4` by `rfl`).

   **6.6 Decompose `r_mix`.** `rcases card57_gf2_gate_cases c.program r_mix with ⟨hempty, -⟩ | ⟨isXor, v, v', hlt, hlt', hsupp, hval⟩`.
   * Constant branch: `r_mix ∈ G_mix c` gives `wireUsesObs c (.gate r_mix)`, i.e. some `i ∈ wireSupport (.gate r_mix) = ∅`. Contradiction.
   * Binary branch: from `r_mix ∈ G_mix c` and `hsupp`, `hobsU : ∃ i ∈ supp v ∪ supp v', i.val < 64` and
     `hguessU : ∃ i ∈ supp v ∪ supp v', 64 ≤ i.val`. `hv r hr := hNG r (hlt r hr)`, same for `v'`.
     Apply `mixed_gate_wire_split c v v' hv hv' hobsU hguessU`.

   **6.7 Key step (stated once, used twice).** Claim: for wires `vg vo` and `op : Bool → Bool → Bool` with
   `op ∈ {xor, and}` encoded by `isXor`, if `vg = .input (Fin.natAdd 64 j)`, `vo` is
   (`.input (Fin.castAdd D i)` for some `i`) or (`.gate r` with `wireUsesObs c (.gate r)` and `r.val < r_mix.val`),
   and `∀ w, w_b = (if isXor then V vg w ^^ V vo w else V vg w && V vo w)`, then `False`.
   *Proof.* `guessOnly_outputs_cover_inputs c hinj hGguess hguessD j` gives `m ∈ S_guess c` with
   `c.outputs m = .input (Fin.natAdd 64 j) = vg`; hence `V vg w = V (c.outputs m) w = w_m` (`hout m`).
   `5 ≤ m.val` (6.3). `m ≠ b`: else `c.outputs b` would be both `.input _` and `.gate r_mix` (constructor
   clash, `Wire.noConfusion`/`simp`). `Y w := V vo w`: in the input case `Y w = o_i(w)` (`hobsIn i w`), giving
   `hY = inl ⟨i, _⟩`; in the gate case `¬wireUsesGuess c (.gate r)` by hNG, so `r = r_obs` (hObsGate) and
   `Y w = w_4` (`h4`), giving `hY = inr _`. Apply `card58A_close obs hobs b m hb5 hm5 (Ne.symm/…) isXor
   (V vg) (V vo) _ hY _` with `hval` from the hypothesis.

   **6.8 The two branches of 6.6.** Left disjunct of s4: `vg := v`, `vo := v'`; `hval w` combined with
   `hb w` gives `w_b = (if isXor then V v w ^^ V v' w else V v w && V v' w)`; for the gate alternative the
   earlier-ness `r.val < r_mix.val` is `hlt' r rfl`. Apply 6.7. Right disjunct: `vg := v'`, `vo := v`; the
   identity is rewritten with `Bool.xor_comm` / `Bool.and_comm` after `cases isXor`
   (`hlt r rfl` for earlier-ness). Apply 6.7. Both branches give `False`. ∎

   Recommended formal shape: prove 6.7 as a `have key : ∀ (vg vo : Wire _ _) (j : Fin D), … → False`
   inside the proof, then two calls.

## 4. Supporting Evidence & Positive Test Cases

Script `scratch/check_regimeA.py` (reads the real `obsTable` from `Minecraft/Slop.lean`; `obs(seed64 r) = T[r]`),
output reproduced verbatim:

```
close: and True xor_w4 True BF1 True not_zero_B0_16 True direct True
o_i != w_4 somewhere on B0 for every i: True
mixed_gate_wire_split toy: cases 36 violations 0
guess_inputs_cover brute force: instances 24 bad 0
```

Meaning:
* **s5 leaves.** For every `b ≠ m` in `5..63` (3422 ordered pairs): at `twoPow 64 b`, `w_b = 1`, `w_m = 0`
  (kills `and`), and `w_4 ^ w_m = 0` (kills `xor` with `w_4`). BF1 holds for all `r < 16`, `4 ≤ k < 64`.
  On the real table `not_zero_B0_16` holds for all 64 obs bits, and directly no `(i, b, m)` satisfies
  `o_i(w) = w_b ^ w_m` on all of B0[:16].
* **s4 toy model.** Inputs: obs `{0,1,63}`, guess `{64,65}`; gates with every support of size ≤ 2. Over all
  36 ordered pairs satisfying the hypotheses (no guess-using gate wire, union uses both kinds), the
  conclusion held every time.
* **s2 brute force.** For `D ≤ 3`, every injective assignment of `|T|` outputs to guess inputs with
  `|T| = D` covers all of `Fin D` (24 instances, 0 failures).
* **Worked instance of the assembly.** Suppose (towards contradiction) `r_mix = xor(u_j, gate r_obs)`,
  output `b = 7`, `u_j` is output `m = 9`. Then `w_7 = w_9 ^ w_4` for all `w`; at `w = twoPow 64 7` this reads
  `1 = 0 ^ 0`. If instead `r_mix = xor(u_j, o_3)`: `o_3(w) = w_7 ^ w_9`; on B0[:16] the right side is 0, but the
  table has `o_3(ofNat 64 r) = r.testBit 3` (low_lt4) which is 1 at `r = 8`. Contradiction, matching the
  `not_zero_B0_16` route.

**Why each child is massively easier than the target.** s1 is unfolding of definitions (no cases).
s2 is one pigeonhole count. s3 is a generic fact about one gate of any GF(2) program (independent of
`obs`, `D`, the inversion hypothesis). s4 is a two-wire support lemma with four syntactic cases. s5 is a
circuit-free Boolean statement with three leaves, each a single evaluation. The target, by contrast, has
to combine the inversion witness, the class bookkeeping, the gate structure and `DecObsProps`; s6 does
that combination with all hard facts supplied.

## 5. Adversarial Refutation & Falsification Attempts

1. **Could output 4 be an obs input?** Then `o_i = w_4`; the proved `obsInput_output_lt_four` says an output
   that is an obs input has index `< 4`; `4 < 4` is false. (Sanity: `o_4 = !w_4` by `low_eq4`, so the
   tempting `i = 4` is indeed excluded.) Handled in 6.5.
2. **Could the obs-side wire of `r_mix` be a gate other than `r_obs`?** A gate wire of `r_mix` is earlier,
   not guess-using (hNG); if it uses obs it is in `G_obs = {r_obs}`. If it uses neither (a `G_const` gate),
   it cannot provide the obs index, and s4 puts the obs index in the non-guess wire, so this wire must use
   obs. Covered.
3. **Could both wires of `r_mix` be the same guess input / could the guess side be a gate?** The guess side
   cannot be a gate (gates feeding `r_mix` are not guess-using). If both wires were guess inputs, the obs
   index would be missing, contradicting `wireUsesObs (gate r_mix)`; s4's hypotheses encode exactly this.
4. **Index boundary for B0[:16].** BF1 needs `k ≥ 4`; we use it for `b, m ≥ 5`. `m ≥ 5` because `m ∈ S_guess`
   is disjoint from `S_obs = {0..4}`; `b ≥ 5` because `b ∈ S_mix` is disjoint from `S_obs`. If `S_obs` were
   smaller this step would fail (e.g. `o_0 = w_1 ^ w_0 ^ …` style low-index identities), but `hobsSet` pins it.
5. **`m = b`?** Impossible: `c.outputs m` is an input wire, `c.outputs b` is a gate wire. Needed for the
   `twoPow 64 b` leaves (`w_m = 0` there).
6. **Degenerate `D = 0`.** Then `S_guess = ∅`, and there is no guess input, so s4's conclusion
   (`∃ j : Fin 0`) is uninhabited — consistent, because then `r_mix` cannot use guess, contradicting
   `r_mix ∈ G_mix`; formally s4's `hguessU` can't be satisfied (`64 ≤ i.val < 64 + 0`), and s4 still holds
   vacuously. No step divides by or indexes into an empty type unguardedly (s2 is only called on a given `j`).
7. **Constant gate branch of s3.** Excluded since `r_mix` has nonempty support. Also `const` gates feeding
   `r_mix` are harmless (they are neither obs- nor guess-using; s4 ignores them).
8. **Order of wires.** `gf2Interp .xor x = x 0 ^^ x 1`, `.and = x 0 && x 1` — the `if isXor` form of s3 keeps
   the order `v, v'`; s6.8 swaps via `Bool.xor_comm`/`Bool.and_comm`. s5 is stated with the guess value
   first, which is what 6.7 produces.
9. **`RawBits.toBits` on `u64`.** Probe confirms `RawBits.toBits o = o` is accepted by `rfl`, so s1(ii)'s
   statement with `(obs w).getLsbD i.val` is the literal value of `inputWires_castAdd`.

No counterexample found; every leaf ends in an explicit contradiction.

## 6. Freshness & Anti-Recycling Audit

* §5/§6 of the briefing: 0 proof attempts, 0 decomposition attempts, no retired subgoals; own
  `findings.md` did not exist. Nothing recycled.
* `card57_gf2_gate_cases` is an **unproved node of the card57 branch taken as a `[LEMMA]` dependency**
  (step s3), statement copied verbatim from `get_node_report`. This is a DAG edge, not a citation and not a copy.
* Proved lemmas used (from §10, cited by exact name): `wire_class_facts`, `obsInput_output_lt_four`.
* New names `circuitInverts_trace_values`, `guessOnly_outputs_cover_inputs`, `mixed_gate_wire_split`,
  `card58A_close` do not occur in `get_accessible_nodes`. The parent blueprint's `gf2_program_lines_spec`,
  `guess_inputs_cover`, `obs_linear_relations` were never declared as nodes and are not reused by name; s2 is a
  narrower, differently stated relative of the parent's `guess_inputs_cover(i)`.
* Every Lean name used in sketches was confirmed by `#check` in `scratch/probe.lean`: `inputWires_castAdd`,
  `inputWires_natAdd`, `Program.trace_input`, `Program.wireSupport_input`, `Circuit.eval`,
  `BitVec.getLsbD_ofFnLE`, `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`,
  `Finset.card_eq_one`, `Finset.card_eq_zero`, `Finset.surj_on_of_inj_on_of_card_le`,
  `Finset.card_le_card_of_injOn`, `Finset.mem_singleton`, `Finset.notMem_empty`, `Wire.input.inj`,
  `Fin.natAdd_inj`, `Fin.castAdd_inj`, `Bool.xor_comm`, `Bool.and_comm`, `DecObsProps.not_zero_B0_16`;
  and all five `[LEMMA]` statements elaborate.

## 7. Open Risks

* **s3 is owned by another branch.** If `card57_gf2_gate_cases` stalls, s6 waits on it. It is a generic true
  statement with a known proof route (parent blueprint's `gf2_program_lines_spec` sketch), so the risk is
  schedule, not correctness.
* **s6 length.** The assembly is elementary but has many small bookkeeping facts (6.3). If a prover finds it
  long, 6.7 can be lifted to its own lemma without changing anything else.
* **Dependent-type friction in s4** when rewriting `idx = Fin.natAdd 64 j`: use `Fin.ext` with
  `Fin.val_natAdd`/`simp [Fin.natAdd]; omega`, as already done in `Minecraft/Slop.lean` (the `hSguess_input`
  block of the main theorem uses exactly this pattern).
