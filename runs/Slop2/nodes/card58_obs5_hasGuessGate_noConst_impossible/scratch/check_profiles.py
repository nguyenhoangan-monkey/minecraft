"""Enumerate gate-class layouts allowed by the hypotheses and check the case split of the plan.

Gates 0..size-1 get a class in {obs, guess, mix} (G_const is empty). Constraints:
size <= 3, at least one guess gate, at least one mix gate (r_out). For every choice of r_out
among the mix gates we check:
  Case A: every gate below r_out is guess, or
  Case B: exactly one gate j below r_out is non-guess, every gate below j is guess,
          and every non-guess gate is j or r_out.
"""
from itertools import product

bad = []
n = 0
for size in range(1, 4):
    for cls in product(["obs", "guess", "mix"], repeat=size):
        if "guess" not in cls or "mix" not in cls:
            continue
        for rout in [i for i in range(size) if cls[i] == "mix"]:
            n += 1
            below = [i for i in range(rout) if cls[i] != "guess"]
            nonguess = [i for i in range(size) if cls[i] != "guess"]
            if not below:
                continue  # Case A
            ok = (len(below) == 1 and all(cls[k] == "guess" for k in range(below[0]))
                  and set(nonguess) <= {below[0], rout})
            if not ok:
                bad.append((cls, rout))
print("layouts checked:", n, "violations:", bad)
