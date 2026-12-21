import Lean.Replay

/-!
Replay the two research libraries in import order in one Lean kernel
environment. Only imports outside these libraries form the initial base.
The replay environment grows one module at a time. It includes private
declarations, using the same Lean.Environment.replay as leanchecker.
-/

open Lean

private def localModule (m : Name) : Bool :=
  (`Tidal).isPrefixOf m || (`BianchiIX).isPrefixOf m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Tidal}] {}
  let modules := source.header.moduleNames
  let mut libs : NameSet := {}
  for m in modules, data in source.header.moduleData do
    if localModule m then
      for i in data.imports do
        unless localModule i.module do
          libs := libs.insert i.module
  let mut checked ← importModules (libs.toList.toArray.map fun m => {module := m}) {}
  if checked.header.moduleNames.any localModule then
    throw <| IO.userError "The replay base must not contain project modules"
  let mut count := 0
  let mut proofs := 0
  let mut safe := 0
  for m in modules, data in source.header.moduleData do
    unless localModule m do continue
    let mut block := {}
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial then safe := safe + 1
      if ci.isTheorem then
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Cannot replay {ci.name}"
        proofs := proofs + 1
      block := block.insert ci.name ci
    try
      checked ← checked.replay block
    catch e =>
      throw <| IO.userError s!"Replay failed in {m}: {e}"
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial && (checked.toKernelEnv.find? ci.name).isNone then
        throw <| IO.userError s!"Missing declaration {ci.name} after replay of {m}"
    count := count + 1
    if count % 100 == 0 then IO.println s!"{count} modules through {m}"
  let mut audited := 0
  let audit ← IO.FS.readFile "Audit.lean"
  for line in audit.splitOn "\n" do
    if line.startsWith "#print axioms Tidal." then
      let name := (line.drop "#print axioms ".length).trimAscii.toString.toName
      unless (checked.toKernelEnv.find? name).any (·.isTheorem) do
        throw <| IO.userError s!"Theorem {name} was not replayed"
      audited := audited + 1
  if audited == 0 then throw <| IO.userError "Missing explicit theorem checks"
  IO.println s!"Verified {audited} audited theorem names in the replayed environment."
  IO.println s!"Replayed {count} modules ({safe} safe entries, including {proofs} theorems)."
