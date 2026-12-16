---
# Feel free to add content and custom Front Matter to this file.
# To modify the layout, see https://jekyllrb.com/docs/themes/#overriding-theme-defaults

# layout: home
usemathjax: true
---

# Minecraft PRNG & Seed Recovery

An ongoing formal verification and cryptanalysis project in the Lean 4 theorem prover modeling Minecraft's world-generation pseudorandomness (`Xoroshiro128++`, `SplitMix64`, `xSetSeed`, and `decorationSeed`).

* [Web Blueprint](./blueprint/) (interactive theorem statements, proofs, and dependency graph)
* [PDF Blueprint](./blueprint.pdf)
* [Lean 4 API Documentation](./docs/)

# Information about the project

The project is maintained by [nguyenhoangan-monkey](https://github.com/nguyenhoangan-monkey/minecraft). It includes machine-checked bit-sufficiency bounds, lower-bound impossibility results via Grassmann's dimension formula, and LRAT-verified state-recovery circuits in Lean 4.
