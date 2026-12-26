"""Compare the IMMUTABLE_CONTEXT block of the recovered proof with sibling/parent scaffolds,
and check the target signature in the recovered proof against context.md section 2."""
import difflib
import pathlib
import re

node = pathlib.Path(__file__).resolve().parent.parent
nodes = node.parent


def block(text, tag):
    m = re.search(r"-- \[START_%s\]\n(.*?)-- \[END_%s\]" % (tag, tag), text, re.S)
    return m.group(1) if m else None


rec = (node / "scratch" / "recovered_proof.lean").read_text()
rec_ctx = block(rec, "IMMUTABLE_CONTEXT")
for other in ["decoration_seed_1_1_3_2pow58_impossible", "regime_card57_impossible",
              "regime_card58_impossible", "obs_only_regime_bounds"]:
    p = nodes / other / "proof_scaffold.lean"
    if not p.exists():
        print(other, ": no scaffold")
        continue
    ctx = block(p.read_text(), "IMMUTABLE_CONTEXT")
    if ctx is None:
        print(other, ": no immutable block")
        continue
    if ctx == rec_ctx:
        print(other, ": IMMUTABLE_CONTEXT identical")
    else:
        print(other, ": IMMUTABLE_CONTEXT differs")
        for line in difflib.unified_diff(rec_ctx.splitlines(), ctx.splitlines(), lineterm="", n=1):
            print("   ", line)

# Signature check against context.md
ctxmd = (node / "context.md").read_text()
sig = re.search(r"Target Lean Declaration\*\*:\n```lean\n(.*?)```", ctxmd, re.S).group(1)
norm = lambda s: re.sub(r"\s+", " ", s).strip()
proof = block(rec, "PROOF")
thm = re.search(r"(theorem regime_card56_impossible.*?: False)", proof, re.S).group(1)
print("context sig :", norm(sig))
print("recovered   :", norm(thm))
print("equal modulo whitespace and _hcap rename:",
      norm(sig).replace("(hcap", "(_hcap") == norm(thm))
print("sorry count in recovered:", rec.count("sorry"), " native_decide:", rec.count("native_decide"))
