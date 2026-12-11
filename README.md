This is a formalization/documentation of everything MC@H has tried

Credit to Pseudogravity's https://github.com/pseudogravity/xoroshiro,
especially for the code used to make the CircuitGenerator scattered
around 
https://github.com/pseudogravity/xoroshiro/blob/main/solution-vector-to-symbolic-algo-001.ipynb
and
https://github.com/pseudogravity/xoroshiro/blob/main/fullsystem-003-tosymbolic.ipynb


also I take

https://github.com/pseudogravity/xoroshiro/blob/main/state_matrix_regular.npz


# python

Generate Pseudogravity's 64-bit solution (first entry) into Pseudogravity's namespace
```bash
python3 Python/codegen.py --target lean --params 64,49,21,28,17 --namespace Pseudogravity --output Minecraft/Xoroshiro/Pseudogravity/Rand64.lean
```

Mass-generate all 10 entries from ashdash.txt into Ashdash's namespace
```bash
python3 Python/batch.py Python/ashdash.txt --namespace Ashdash --out-dir Minecraft/Xoroshiro/Ashdash
```