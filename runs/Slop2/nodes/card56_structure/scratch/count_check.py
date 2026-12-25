# Enumerate all natural-number assignments consistent with the card56_structure
# hypotheses: |S_obs| <= 5, |S_mix| <= |G_mix| <= size <= 3, |S_obs|+56+|S_mix| = 64.
sols = []
for size in range(0, 4):
    for gmix in range(0, size + 1):
        for smix in range(0, gmix + 1):
            for sobs in range(0, 6):
                if sobs + 56 + smix == 64:
                    sols.append((size, gmix, smix, sobs))
print("solutions (size, |G_mix|, |S_mix|, |S_obs|):", sols)
assert sols == [(3, 3, 3, 5)]
print("unique: OK")
