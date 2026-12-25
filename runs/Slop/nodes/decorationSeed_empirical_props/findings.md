# `decorationSeed_empirical_props`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0)
```

The 64 test seeds `seed64 r` certify the observation properties used by every
later exclusion. Low bits match the seed, bit 4 is flipped, the dual rows
certify linear independence of weight at most 6, and each remaining table fact
is an `orMaskList` all-ones check transported along `obsTable_eq`.

The tables `obsTable`, `dualRows`, `u62Cert`, and `u65Cert` live in
`Example_1_0.lean`. `scratch/verify.py` recomputes `decorationSeed` independently
and checks the same tables.
