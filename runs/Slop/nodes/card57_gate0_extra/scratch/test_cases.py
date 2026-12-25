from itertools import product
# Check: A = O xor U  =>  U = A xor O  and  O = A xor U
for A, O, U in product([False, True], repeat=3):
    if A == (O ^ U):
        assert U == (A ^ O) and O == (A ^ U), (A, O, U)
        print("A,O,U =", A, O, U, " U=A^O:", A ^ O, " O=A^U:", A ^ U)
print("xor rearrangements OK")
