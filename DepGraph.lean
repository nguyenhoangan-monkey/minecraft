import Lean

open Lean

def targetPrefix : Name := `Minecraft.Xoroshiro.StateRecovery

/-- Check whether `n` is an `abbrev` (or `@[reducible] def`). -/
def isAbbrev (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo v) =>
    v.hints.isAbbrev ||
    match getReducibilityStatusCore env n with
    | .reducible => true
    | _ => false
  | _ => false

/-- Check whether `n` is defined in a module under `targetPrefix`. -/
def isLocalDecl (env : Environment) (n : Name) : Bool :=
  if n.isInternal || n.isInternalDetail then false
  else match env.getModuleIdxFor? n with
  | some idx =>
    let mod := env.header.moduleNames[idx.toNat]!
    targetPrefix.isPrefixOf mod
  | none => false

/-- Emit a Graphviz DOT graph of theorem/def dependencies. -/
def dumpDot (env : Environment) (onlyTheorems : Bool := false) (excludeAbbrevs : Bool := true) : String := Id.run do
  let shouldInclude (n : Name) : Bool :=
    isLocalDecl env n && !(excludeAbbrevs && isAbbrev env n)
  let mut nodes : Array (Name × Bool) := #[]
  let mut edges : Array (Name × Name) := #[]
  for (name, cinfo) in env.constants.map₁ do
    if !shouldInclude name then continue
    let isThm := match cinfo with | .thmInfo _ => true | _ => false
    if onlyTheorems && !isThm then continue
    nodes := nodes.push (name, isThm)
    for dep in cinfo.getUsedConstantsAsSet do
      if dep != name && shouldInclude dep then
        if !onlyTheorems || (env.find? dep).any (fun | .thmInfo _ => true | _ => false) then
          edges := edges.push (name, dep)

  let mut out := "digraph Deps {\n  rankdir=BT;\n  node [shape=box, fontname=\"monospace\", fontsize=10];\n"
  for (n, isThm) in nodes do
    let color := if isThm then "#dceefb" else "#f4f4f4"
    out := out ++ s!"  \"{n}\" [style=filled, fillcolor=\"{color}\"];\n"
  for (src, dst) in edges do
    out := out ++ s!"  \"{dst}\" -> \"{src}\";\n"
  return out ++ "}\n"

def main : IO Unit := do
  -- `run_cmd` / `#eval` also works, or run via `lake env lean --run DepGraph.lean`
  let env ← importModules #[{ module := `Minecraft.Xoroshiro.StateRecovery, importAll := true }] {}
  IO.FS.writeFile "deps.dot" (dumpDot env (onlyTheorems := false))
  IO.println "Wrote deps.dot"
