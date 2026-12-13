# Minecraft@Home Lean repo

This is a formalization/documentation of two seedcracking projects in Minecraft folder, one for Decoration (hard), another for Xoroshiro (easier, theoretically a subproblem of Decoration, practically a launchpad of sorts).

You can find the reference algorithm at [Minecraft/Reference.lean](Minecraft/Reference.lean). Please read it before continuing.

Thank you to the [Leap CLI](https://github.com/billkunghappy/LEAP-CLI) that for some random reason, gemini's antigravity recommended to me while orchestrating. it's a god send


# Guide
There are two big folders, Python and Minecraft. Minecraft is the core lean code, Python is just a scratchpad for myself. Decoration works on the reversal of the DecorationSeed algorithm while Xoroshiro works on the (toy) reversal of the core of the DecorationSeed algorithm, which is a variant of the Xoroshiro128++ cypher. The whole thing is under a Minecraft namespace.

In [Minecraft.Xoroshiro](https://github.com/nguyenhoangan-monkey/minecraft/tree/main/Minecraft/Xoroshiro) are:
- [Minecraft.Xoroshiro.Circuit](https://github.com/nguyenhoangan-monkey/minecraft/tree/main/Minecraft/Xoroshiro/Circuit), which hold the (inefficient) script for generating the reversal algorithm of Xoroshiro128++ by giving it a 768 bit solution bits. It is a rewrite of [gen.py](Python/gen.py). It consists of three parts:
    - [Minecraft.Xoroshiro.Circuit.IR](Minecraft/Xoroshiro/Circuit/Synth.lean) (intermediate circuit representation model)
    - [Minecraft.Xoroshiro.Circuit.Synth](Minecraft/Xoroshiro/Circuit/Synth.lean) (generation of the Lean object), and
    - [Minecraft.Xoroshiro.Circuit.Codegen](Minecraft/Xoroshiro/Circuit/Codegen.lean) (to Cuda, as a toy)
- [Minecraft.Xoroshiro.Reversal](Minecraft/Xoroshiro/Reversals.lean) - two known ways to reverse: one is using the output that spits out from the Python script at [Pseudogravity.lean](Minecraft/Xoroshiro/Pseudogravity.lean), another is using my Minecraft.Xoroshiro.Circuit to make the solution of 40 bits.
- [Minecraft.Xoroshiro.StateRecovery](https://github.com/nguyenhoangan-monkey/minecraft/tree/main/Minecraft/Xoroshiro/StateRecovery) for context:
> * 2 full nextLong()s → 128-bit state: down to 2^40 guesses in a fraction of a second. nobody's broken 39 yet (estimated local-rule floor is ~37–38 bits).
- Given that after years of using Z3/SMT Python to find a solution that require less than 40 bits of guessing (given perfect output of Xoroshiro128++), I set out to find a proof to whether it's true or not. I use [CSlib](https://github.com/leanprover/cslib) and [Mathlib](https://github.com/leanprover-community/mathlib4) here.
    - [Minecraft.Xoroshiro.StateRecovery.Definition](Minecraft/Xoroshiro/StateRecovery/Definition.lean) - Defining the problem with cryptographic bounds by CSlib
    - [Minecraft.Xoroshiro.StateRecovery.Model](Minecraft/Xoroshiro/StateRecovery/Model.lean) - Model the potential "class" of solutions and datatypes used to represent the conjectures
    - [Minecraft.Xoroshiro.StateRecovery.Statements](Minecraft/Xoroshiro/StateRecovery/Statements.lean) - The conjecture, a comprehensive listing
    - [Minecraft.Xoroshiro.StateRecovery.LinearCarry](Minecraft/Xoroshiro/StateRecovery/LinearCarry.lean) - Completion of conjecture 1a (unpruned) and 1c, which verifies 40-bit baseline and proves F<sub>2</sub>-linear augmentation adds no power over 768-bit masks
    - [Minecraft.Xoroshiro.StateRecovery.Pruning](Minecraft/Xoroshiro/StateRecovery/Pruning.lean) - Nothing on it, intended to be for proof of conjecture 1a, 1b and 1d, which connects `ast` is a subset of `PrunedCircuitIRFast`, calibrates at 2^40 bound, and exposes the `VerifiedUnranker` hook
    - [Minecraft.Xoroshiro.StateRecovery.AntiCheat](Minecraft/Xoroshiro/StateRecovery/AntiCheatn.lean) - Nothing inside yet, intended to be for proof of conjecture 2a and 2b, which instantiates `UFast` with a concrete bounded-gate / affine + LUT class so no search can be smuggled 
    - [Minecraft.Xoroshiro.StateRecovery.Tetrahedron](Minecraft/Xoroshiro/StateRecovery/Tetrahedron.lean) - The grand prize. Intended to be for conjecture 3a, 3b and 3c, which verifies this following comment by CactusDuper:
    > represent constraints as affine space over gf(2) model each full adder as a Boolean tetrahedron, K = { 000, 001, 010, 100 } compute joint proj and intersections of tetrahedrons that are interconnected reduce relaxed candidate domain from 2^40 -> 2^35.5
    > it’s restricting candidate assignments for a given pair of outputs not restricting original eligible seeds 
- [Minecraft.Reconstructor](Minecraft/Reconstructor.lean) - Abstract API used to represent various typeclasses in lean 

## Picawawa4000 introduction
**Background**

xoroshiro128++ is one of two pseudo-random number generators (PRNGs) that Minecraft uses. PRNGs can be thought of as algorithms that keep an internal state and output numbers based on this state. As long as the transformation is arcane enough, deducing the state from the outputs should be impossible.

Initially, Minecraft only used java.util.Random (which I will refer to as CheckedRandom, in accordance with Yarn conventions) to generate all of its random numbers. That algorithm has been cracked for a long time; that is, if one has two outputs from the algorithm, they can determine its initial state. From there, they can easily figure out all future outputs.

However, in 1.18 Minecraft introduced a new PRNG: xoroshiro128++. xoroshiro is short for "XOR, rotate, shift, rotate", which are the essential instructions of this PRNG. As of now, it has not been cracked, mostly due to the complexity of its operations and the fact that, unlike CheckedRandom, which has a 48-bit state, it has a 128-bit state (hence the "128" in xoroshiro128++).

**Algorithm**

This is how xoroshiro128++ works (in pseudocode):

```
output1 := rol(lo + hi, 17) + lo
hi := hi ^ lo
newLo := rol(lo, 49) ^ hi ^ (hi << 21)
newHi := rol(hi, 28)
output2 := rol(newLo + newHi, 17) + newLo
```

where:

* ^ is the bitwise XOR (exclusive-OR) operator,
* << is the bitwise shift-left operator, and
* `rol` is the bitwise rotate-left operator.

`newLo` and `newHi` are then reused as `lo` and `hi` in the next iteration.



## Pseudogravity's description of two big problems
Credit to Pseudogravity's https://github.com/pseudogravity/xoroshiro,
especially for the code used to make the CircuitGenerator scattered
around 
https://github.com/pseudogravity/xoroshiro/blob/main/solution-vector-to-symbolic-algo-001.ipynb
and
https://github.com/pseudogravity/xoroshiro/blob/main/fullsystem-003-tosymbolic.ipynb

### Decoration
Background and Forward Implementation

In the attached file worldtodecoration.cpp, we provide a self‑contained reference implementation of the forward algorithm, which calculates the decoration seed for any combination of world seed and coordinate pair.

Xoroshiro128PlusPlus prng
prng.xSetSeed(worldSeed)

a = prng.nextLongJ() | 1
b = prng.nextLongJ() | 1

decorationSeed = (a * blockX + b * blockZ) ^ worldSeed
xSetSeed() seeds a fresh instance of Xoroshiro128++ with the 64‑bit world seed.
nextLongJ() uses the top 32 bits from two consecutive PRNG outputs, so four PRNG calls are made in total to obtain a and b.
blockX and blockZ refer to the block coordinates at the chunk corner and are always multiples of 16:
blockX = 16 * chunkX
blockZ = 16 * chunkZ
Given worldSeed, chunkX, and chunkZ, the program returns a, b, and the resulting decoration seed.

Core Challenge and Baseline Solution

Right now, there is no efficient method to determine the world seed from the decoration seed. For this bounty competition, we are challenging you to develop a fast algorithm to solve this reverse problem. Given the values of decoration seed, chunk x, and chunk z, your code should output all matching 64‑bit world seeds.

The current best known strategy is brute‑forcing over possible world seeds, leveraging the fact that the least‑significant five bits of the decoration seed must equal the last five bits of world seed + blockX + blockZ. This requires up to 2**59 checks. We have implemented this algorithm as a CUDA kernel in decorationreverse.cu, which serves as the baseline solution for this competition.


### XSetSeed
Overview

Minecraft uses the Xoroshiro128++ pseudorandom number generator, which has a 128-bit internal state. This bounty problem focuses on how that PRNG is seeded. Minecraft seeds such as world seeds, decoration seeds, and similar values are only 64 bits long, and those 64 bits are converted into the 128-bit Xoroshiro128++ state using the function xSetSeed().

If the full 128-bit output state of xSetSeed() is known, then, due to the mathematical form of this function, recovering the original 64-bit seed is easy. However, because there are only 2**64 possible inputs, there are also only 2**64 valid outputs, not 2**128. This suggests that one should not need the full 128 bits of output to solve for the seed. In principle, 64 bits of information should be enough.

Your challenge is to devise an efficient algorithm which takes a set of 64 linear constraints defined on the 128 output bits of xSetSeed() and returns all matching 64-bit inputs which satisfy those constraints. An efficient solution would have dramatic implications for the efficiency of all future xoroshiro reversal algorithms.

Background and Forward Implementation

In the attached file xsetseed.cpp, we provide a self-contained reference implementation of the forward algorithm, which computes the 128-bit Xoroshiro128++ state corresponding to a given 64-bit seed.

#include <cstdint>

static inline uint64_t splitMix64(uint64_t x)
{
    constexpr uint64_t kMix1 = 0xBF58476D1CE4E5B9ULL;
    constexpr uint64_t kMix2 = 0x94D049BB133111EBULL;

    x = (x ^ (x >> 30)) * kMix1;
    x = (x ^ (x >> 27)) * kMix2;
    x = x ^ (x >> 31);
    return x;
}

static inline void xSetSeed(uint64_t s, uint64_t* lo, uint64_t* hi)
{
    constexpr uint64_t kSilver = 0x6A09E667F3BCC909ULL;
    constexpr uint64_t kGolden = 0x9E3779B97F4A7C15ULL;

    s ^= kSilver;
    *lo = splitMix64(s);
    *hi = splitMix64(s + kGolden);
}
Given a 64-bit seed s, the program returns two 64-bit values, lo and hi, which together form the 128-bit internal state.

For this competition, the goal is not to recover s from the full values of lo and hi, but rather from a set of 64 linear constraints imposed on those 128 output bits.

Imagine that lo and hi together form a binary vector of length 128. One may then define a 128 x 64 binary constraint matrix and a length-64 binary target vector. The constraints are of the form

target = matrix @ {lo, hi} mod 2
where @ denotes matrix multiplication over GF(2).

In the supplied input format, the target is represented by a 64-bit integer, and the matrix is represented by a list of 128 64-bit integers. To evaluate the matrix multiplication, select from the 128 rows all rows corresponding to positions of 1-bits in lo and hi. The first row corresponds to the most-significant bit of lo, and the 65th row corresponds to the most-significant bit of hi. XOR all selected rows together. If the result equals the target, then the seed is a match.

Located in this repo is a text file containing an example constraint matrix and target, as well as a seed s which fulfills the constraints. Also included is constraint-generator.py, which was used to generate the example matrix.

Core Challenge and Baseline Solution

Right now, there is no known efficient method for solving this reverse problem beyond performing a full 64-bit brute force. For this bounty competition, we are challenging you to develop a fast algorithm to solve it.

Given the values of target and matrix, your code should output all matching 64-bit seeds s such that

target = matrix @ xSetSeed(s) mod 2
On average, we expect one solution for a random instance, but some instances yield none or multiple. Your program must handle all cases.

The current best known strategy is brute-forcing over all possible 64-bit seeds. We have implemented the fastest known version of this approach as a CUDA kernel in xsetseedreverse.cu, which serves as the baseline solution for this competition. On an RTX 5090, this code achieves roughly 580 billion seeds per second, implying a runtime of around one year for a full search. It uses a trick which searches the seed space in a non-consecutive order so that the hi value of one seed becomes the lo value of the next, reducing the number of splitMix64() calls required.




lake env lean --run DepGraph.lean


python -c '
import json, networkx as nx
from pyvis.network import Network

g = nx.nx_pydot.read_dot("deps.dot")
net = Network(height="100vh", directed=True)
net.from_nx(g)
net.set_options(json.dumps({
    "physics": {
        "solver": "barnesHut",
        "barnesHut": {
            "gravitationalConstant": -4000,
            "centralGravity": 0.15,
            "springLength": 140,
            "springConstant": 0.015,
            "damping": 0.92,
            "avoidOverlap": 0.5
        },
        "maxVelocity": 15,
        "minVelocity": 0.75,
        "stabilization": {"enabled": True, "iterations": 600}
    },
    "interaction": {"navigationButtons": True, "keyboard": True}
}))
net.show("deps.html", notebook=False)
'
open deps.html
