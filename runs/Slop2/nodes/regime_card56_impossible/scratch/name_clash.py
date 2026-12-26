"""Look for the helper names introduced by the recovered proof in other nodes' scaffolds,
to flag possible duplicate-declaration clashes at assembly time."""
import pathlib
import re

node = pathlib.Path(__file__).resolve().parent.parent
nodes = node.parent
names = ["trueBits", "pair_pattern_lo", "pair_pattern_hi", "digitBits_support_bound",
         "card56_structure", "mixed_gate_semantics", "gate_step_extra_wire",
         "card56_final_count", "boolBin"]
for p in sorted(nodes.glob("*/proof_scaffold.lean")):
    if p.parent == node:
        continue
    text = p.read_text()
    hits = []
    for n in names:
        if re.search(r"^\s*(?:private\s+)?(?:noncomputable\s+)?(?:def|lemma|theorem|abbrev)\s+%s\b" % n,
                     text, re.M):
            hits.append("DECL " + n)
        elif re.search(r"\b%s\b" % n, text):
            hits.append("use " + n)
    print(p.parent.name, hits)
