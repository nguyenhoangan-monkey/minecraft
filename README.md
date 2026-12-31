# Minecraft@Home Lean repo

Hey! this code is for showing how can I reverse Minecraft world generation in Lean 4. It is based on the `decorationSeed` (which has the actual work) and the underlying Xoroshiro128++ two-output map (a subproblem, mainly for me to practice how to use Lean and AI). This problem has troubled the Minecraft@Home team and a lot of the "solutions" to the problem are quite bogus, so my goal is to use lean to see how many candidate "guesses" a decoder must consider with circuit-size constraints (so you don't just do 2^59 precomputation to solve the problem in 1 go).

You can find the reference algorithm at [Minecraft/Reference.lean](Minecraft/Reference.lean). Please read it before continuing.

Credit to Pseudogravity's https://github.com/pseudogravity/xoroshiro,
especially for the code used to make the CircuitGenerator scattered
around 
https://github.com/pseudogravity/xoroshiro/blob/main/solution-vector-to-symbolic-algo-001.ipynb
and
https://github.com/pseudogravity/xoroshiro/blob/main/fullsystem-003-tosymbolic.ipynb


lake env lean --run DepGraph.lean

python -c "import json, networkx as nx; from pyvis.network import Network; net = Network(height='100vh', directed=True, layout=True); net.from_nx(nx.nx_pydot.read_dot('deps.dot')); [e.update({'color': {'color': e.get('color', '#87CEFA'), 'highlight': '#00008B'}}) for e in net.edges]; net.set_options(json.dumps({'nodes': {'shape': 'box'}, 'edges': {'color': {'highlight': '#00008B'}}, 'layout': {'hierarchical': {'enabled': True, 'direction': 'LR', 'sortMethod': 'directed', 'levelSeparation': 220, 'nodeSpacing': 60}}})); net.show('deps.html', notebook=False)"

python3 Python/strip.py Minecraft/Decoration/DontHave3Gates.lean > a.lean
