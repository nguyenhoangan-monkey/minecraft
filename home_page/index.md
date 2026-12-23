---
# Feel free to add content and custom Front Matter to this file.
# To modify the layout, see https://jekyllrb.com/docs/themes/#overriding-theme-defaults

# layout: home
usemathjax: true
---

# Minecraft seed formalization

Lean 4 proofs about invertibility and circuit complexity of Minecraft world seeds and the maps that produce them (`Xoroshiro128++`, `SplitMix64`, `xSetSeed`, and `decorationSeed`). These generators drive procedural terrain in the game engine.

* [Web Blueprint](./blueprint/) (interactive theorem statements, proofs, and dependency graph)
* [PDF Blueprint](./blueprint.pdf)
* [Lean 4 API Documentation](./docs/)

# Information about the project

The project is maintained by [nguyenhoangan-monkey](https://github.com/nguyenhoangan-monkey/minecraft). It includes machine-checked bit-sufficiency bounds, lower-bound impossibility results via Grassmann's dimension formula, and LRAT-verified inversion circuits in Lean 4.
