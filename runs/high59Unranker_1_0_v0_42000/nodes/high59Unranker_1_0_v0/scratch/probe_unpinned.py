import random, runpy
g = runpy.run_path('scratch/check_identities.py', run_name='lib')
random.seed(7)
for d in [2, 3]:
    for bits in [1, 2, 3]:
        f = sum(g['hiFast'](x0, d) != g['mix64'](((x0 ^ g['v0World'](d)) + g['kGolden']) & g['M64'])
                for x0 in ((random.getrandbits(64) & ~(3 << 28)) | (bits << 28) for _ in range(2000)))
        print('delta', d, 'x0[28..29]=', bits, 'failures', f, '/2000')
