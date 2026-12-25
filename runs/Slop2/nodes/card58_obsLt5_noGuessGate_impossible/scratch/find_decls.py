#!/usr/bin/env python3
"""Locate template declarations (line numbers) in the compiled (1,0) development."""
import sys
path = "/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean"
names = sys.argv[1:]
with open(path) as f:
    lines = f.readlines()
for i, line in enumerate(lines, 1):
    for n in names:
        if n in line and (line.lstrip().startswith(("lemma", "theorem", "def", "structure", "abbrev", "private", "noncomputable"))):
            print(i, line.rstrip())
