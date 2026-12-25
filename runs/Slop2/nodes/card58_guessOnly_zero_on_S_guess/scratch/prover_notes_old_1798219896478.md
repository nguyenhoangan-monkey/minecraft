# Prover Notes: card58_guessOnly_zero_on_S_guess

## Mathematical Idea
Bijection (pigeonhole on equal-cardinality finite sets) + structural/strong induction on circuit DAG.

## Closed Informal Proof
Let $D := \text{digitWidth } rs$.
Define:
- $\text{zeroObsEnv} : (\text{Fin } D \to \text{Bool}) \to (\text{Fin } (64 + D) \to \text{Bool})$ by
  $\text{zeroObsEnv } x\ \iota := \text{if } h : \iota.\text{val} < 64 \text{ then false else } x \langle \iota.\text{val} - 64, \text{by omega}\rangle$.
- $\Phi : (\text{Fin } D \to \text{Bool}) \to (S_{\text{guess}}\ c \to \text{Bool})$ by
  $\Phi\ x\ k := c.\text{program.trace gf2Interp (zeroObsEnv } x)\ (c.\text{outputs } k.\text{val})$.

1. **Obs-free wire agreement**: For any $o : \text{u64}$, $g' : \text{Fin } rs.\text{prod}$, and wire $v$ with $\neg \text{wireUsesObs } c\ v$:
   $c.\text{program.trace gf2Interp (inputWires } rs\ o\ g')\ v = c.\text{program.trace gf2Interp (zeroObsEnv (digitBits } rs\ g'))\ v$.
   Proof: By `Program.trace_congr` (or trace congruence on `wireSupport`), for every $\iota \in c.\text{program.wireSupport } v$, $\neg(\iota.\text{val} < 64)$ because $\neg \text{wireUsesObs } c\ v$. Thus $\iota = \text{Fin.natAdd } 64\ \langle \iota.\text{val} - 64, \dots \rangle$, on which both `inputWires rs o g'` and `zeroObsEnv (digitBits rs g')` evaluate to `digitBits rs g' ⟨ι.val - 64, _⟩`.

2. **Surjectivity of $\Phi$**: Given $f : S_{\text{guess}}\ c \to \text{Bool}$, let
   $w' := \text{BitVec.ofFnLE } (\lambda k : \text{Fin } 64 \Rightarrow \text{if } h : k \in S_{\text{guess}}\ c \text{ then } f\ \langle k, h\rangle \text{ else false})$.
   By `hinv w'`, there exists $g'$ with $\text{BitVec.ofFnLE } (c.\text{eval gf2Interp (inputWires } rs\ (\text{obs } w')\ g')) = w'$.
   For any $\langle k, hk\rangle : S_{\text{guess}}\ c$, $hk$ implies $\neg \text{wireUsesObs } c\ (c.\text{outputs } k)$, so by (1), `c.eval`, and `BitVec.getLsbD_ofFnLE`,
   $\Phi\ (\text{digitBits } rs\ g')\ \langle k, hk\rangle = w'.\text{getLsbD } k.\text{val} = f\ \langle k, hk\rangle$.
   Thus $\Phi$ is surjective.

3. **Injectivity of $\Phi$**:
   `Fintype.card (Fin D → Bool) = 2 ^ D = 2 ^ (S_guess c).card = Fintype.card (S_guess c → Bool)` using `hguessD`.
   A surjective function between finite types of equal cardinality is injective (`Finite.injective_iff_surjective` or `Fintype.bijective_iff_surjective_and_card`).

4. **Zero-preservation**:
   Since `G_const c = ∅`, for every gate $r : \text{Fin } c.\text{size}$, $r \notin G_{\text{const}}\ c$, so `wireUsesObs c (Wire.gate r) ∨ wireUsesGuess c (Wire.gate r)`, hence `(c.program.wireSupport (Wire.gate r)).Nonempty`.
   By strong induction on $n : \mathbb{N}$, for all $r : \text{Fin } c.\text{size}$ with $r.\text{val} < n$,
   $c.\text{program.trace gf2Interp } (\lambda \_ \Rightarrow \text{false})\ (\text{Wire.gate } r) = \text{false}$:
   - If gate $r$ is `Gf2Op.const b`, its `wireSupport` is `∅`, contradicting nonemptiness.
   - If gate $r$ is `Gf2Op.xor` or `Gf2Op.and`, its input wires are either `Wire.input _` (evaluating to `false`) or `Wire.gate r'` with $r'.\text{val} < r.\text{val} < n$ (evaluating to `false` by IH). Since `false ^^ false = false` and `false && false = false`, gate $r$ evaluates to `false`.
   Hence for all wires $v$, $c.\text{program.trace gf2Interp } (\lambda \_ \Rightarrow \text{false})\ v = \text{false}$.
   Since `zeroObsEnv (fun _ => false) = (fun _ => false)`, $\Phi\ (\lambda \_ \Rightarrow \text{false}) = (\lambda \_ \Rightarrow \text{false})$.

5. **Conclusion**:
   For the given $w, g$ with `hg` and `hwz`, for every $\langle k, hk\rangle : S_{\text{guess}}\ c$,
   $\Phi\ (\text{digitBits } rs\ g)\ \langle k, hk\rangle = w.\text{getLsbD } k.\text{val} = \text{false} = \Phi\ (\lambda \_ \Rightarrow \text{false})\ \langle k, hk\rangle$.
   By injectivity of $\Phi$, $\text{digitBits } rs\ g = (\lambda \_ \Rightarrow \text{false})$, giving the first conjunct.
   For the second conjunct, for any $v$ with $\neg \text{wireUsesObs } c\ v$, by (1) and the first conjunct and (4),
   $c.\text{program.trace gf2Interp (inputWires } rs\ (\text{obs } w)\ g)\ v = c.\text{program.trace gf2Interp } (\lambda \_ \Rightarrow \text{false})\ v = \text{false}$.
