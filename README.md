# Minecraft@Home Lean repo

This is a formalization/documentation of two seedcracking projects in Minecraft folder, one for Decoration (hard), another for Xoroshiro (easier, theoretically a subproblem of Decoration, practically a launchpad of sorts).

You can find the reference algorithm at [Minecraft/Reference.lean](Minecraft/Reference.lean). Please read it before continuing.

Credit to Pseudogravity's https://github.com/pseudogravity/xoroshiro,
especially for the code used to make the CircuitGenerator scattered
around 
https://github.com/pseudogravity/xoroshiro/blob/main/solution-vector-to-symbolic-algo-001.ipynb
and
https://github.com/pseudogravity/xoroshiro/blob/main/fullsystem-003-tosymbolic.ipynb


lake env lean --run DepGraph.lean

python -c "import json, networkx as nx; from pyvis.network import Network; net = Network(height='100vh', directed=True, layout=True); net.from_nx(nx.nx_pydot.read_dot('deps.dot')); [e.update({'color': {'color': e.get('color', '#87CEFA'), 'highlight': '#00008B'}}) for e in net.edges]; net.set_options(json.dumps({'nodes': {'shape': 'box'}, 'edges': {'color': {'highlight': '#00008B'}}, 'layout': {'hierarchical': {'enabled': True, 'direction': 'LR', 'sortMethod': 'directed', 'levelSeparation': 220, 'nodeSpacing': 60}}})); net.show('deps.html', notebook=False)"