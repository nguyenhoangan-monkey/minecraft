# How many guesses do three or four gates need?

For the six chunks below, the minimum with at most three gates is $2^{59}$ guesses. The [two-gate decoder](../../Minecraft/Decoration/Naive.lean) attains it. Four gates require at least $9\cdot2^{55}$ guesses. In particular, halving the search at these chunks requires at least five gates.

**Verification boundary.** Lean checks the [collision certificates](../../Minecraft/Decoration/Parity.lean) and [conditional circuit bounds](../../Minecraft/Decoration/GateBound.lean). The finite overlap checks use [panels.cpp](panels.cpp). The last argument for exceptional triples is also outside Lean. The uniform three-gate conjecture remains open.

## Counting guesses

Call positions 5 through 63 high. For each chunk, 59 pairs of worlds have equal decoration seeds and XOR differences spanning the high coordinates. Any parity computed from the observation alone must vanish on each difference. Its mask therefore has no high bit. In particular, every high output needs a guess input.

For $g$ binary gates, suppose that for every set $H$ of $g$ high positions and every set $Q$ of $g$ observation positions, **one pattern on $Q$ occurs with $L$ different assignments on $H$** while the other high bits are one. Then

$$N\ge L\,2^{59-g}.$$

1. **At most $g$ observation bits reach high outputs.** Start with $Q$ empty. Maintain that each wire either reads only guesses and $Q$, or reads no guesses and at most one observation outside $Q$. A binary gate needs at most one addition to $Q$. If both arguments use only observations, cover one of their two possible exceptions. If either uses guesses, cover the other argument's exception if present. The first alternative holds at every high output.
2. **At least $59-g$ high outputs directly copy guesses.** Different outputs cannot share a wire since all worlds must occur. Select $59-g$ direct outputs $P$, let $H$ be the remaining high positions, and pad $Q$ to size $g$.
3. **Each of the $L$ assignments gives a disjoint set of guesses.** The guess bitstrings must be distinct because the observations agree on $Q$. Each has ones on the positions copied to $P$. Clearing any subset preserves legality since no mixed-radix digit increases. Restoring these positions to one recovers the original string. This accounts for $2^{59-g}$ legal guesses per assignment.

This is `GateBound.lowerBound` with 59 target bits. The proof works for any set of hidden target bits and arbitrary gate truth tables with fan-in at most two.

## Checking overlap

For fixed $Q$ and a set $T$ of high zeros, set all other high bits to one and vary the 32 low suffixes. Count the distinct patterns observed on $Q$. Let $m_i$ be the minimum over $|T|=i$ for $i<g$, and take $m_g=1$. Summing over $T\subseteq H$ counts incidences of patterns with high assignments. Among the $2^g$ patterns, one occurs at least

$$\left\lceil 2^{-g}\sum_{i=0}^{g}\binom{g}{i}m_i\right\rceil$$

times. This is `GateBound.ofLayers`. The table gives the minimum of the sum over $Q$, before division and rounding.

| Chunk | Three gates | Four gates | Exceptional $(H,Q)$ pairs for three gates |
|---|---:|---:|---:|
| $(1,1)$ | 41 | 131 | 0 |
| $(1,0)$ | 38 | 131 | 3 |
| $(0,1)$ | 39 | 130 | 4 |
| $(1,-1)$ | 41 | 132 | 4 |
| $(1,3)$ | 41 | 132 | 3 |
| $(5,7)$ | 38 | 131 | 1 |

For $(1,1)$, $m_0+3m_1+3m_2+1\ge41$ gives at least six assignments. Thus $N\ge6\cdot2^{56}>2^{58}$ already. Every row gives at least five assignments for three gates and nine for four.

## Sharp three-gate bound

For each of the 1,354,454,976 pairs $(H,Q)$ of triples, intersect the eight sets of patterns for $T\subseteq H$. A common pattern gives $L=8$. At $(1,1)$ this always works, which checks the premise of `GateBound.sharp_1_1` externally.

At the other chunks a few intersections are empty. If fewer than three observations reach the high outputs, there are at least 62 ways to pad $Q$. If fewer than three high outputs use gates, there are at least 57 choices of $H$. Either freedom suffices to avoid the fewer than 57 exceptional pairs.

Otherwise all three gates supply high outputs. With $P$ fixed, five assignments sharing one observed pattern require at least three distinct guess inputs beyond $P$. Those and the three observations exhaust all six gate inputs. There is no internal edge. Each gate needs a guess, leaving exactly one observation and one guess per gate.

For each of the six pairings let $f_i(q)$ be gate $i$'s output when its guess is zero. For all $4^3$ choices of these unary functions, `force` finds a world with $P$ all ones and $w_i\ne f_i(q_i)$ for all three gates. All three extra guess bits must then be one. Clearing subsets of these and the 56 direct bits yields $2^{59}$ legal guesses.

## Reproduce from the repository root

```sh
lake build
g++ -std=c++20 -O3 -march=native -fopenmp runs/ThreeGate/panels.cpp -o /tmp/mc-panels
/tmp/mc-panels 1 1 3
for chunk in "1 1" "1 0" "0 1" "1 -1" "1 3" "5 7"; do
    /tmp/mc-panels $chunk sharp || exit 1
    /tmp/mc-panels $chunk 4 || exit 1
done
```

Mode `3` runs only the short incidence check. Mode `sharp` includes it. A failed check is inconclusive. A new chunk also needs evidence that its high bits are hidden.
