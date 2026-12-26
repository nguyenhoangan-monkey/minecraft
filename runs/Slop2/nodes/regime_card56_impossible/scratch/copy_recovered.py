"""Byte-exact copy of the recovered proof scaffold into scratch/, with a hash check."""
import hashlib
import pathlib

node = pathlib.Path(__file__).resolve().parent.parent
src = node / "proof_scaffold.lean"
dst = node / "scratch" / "recovered_proof.lean"
data = src.read_bytes()
dst.write_bytes(data)
h1 = hashlib.sha256(data).hexdigest()
h2 = hashlib.sha256(dst.read_bytes()).hexdigest()
print("src", len(data), h1)
print("dst", len(dst.read_bytes()), h2)
print("identical" if h1 == h2 else "MISMATCH")
