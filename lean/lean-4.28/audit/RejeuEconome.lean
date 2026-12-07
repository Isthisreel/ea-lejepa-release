import Lean

open Lean

private def projectModule (n : Name) : Bool := (`EaLejepa).isPrefixOf n

private def logLine (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

/-- Unlike Lean's import-time subsumesInfo, this comparison checks the actual proof too. -/
private def checkRepeat (m : Name) (prev ci : ConstantInfo) : IO Unit := do
  let (.thmInfo a, .thmInfo b) := (prev, ci) |
    throw <| IO.userError s!"{m}: repeated non-theorem {ci.name}"
  let sameType := a.type.equal b.type
  let sameProof := a.value.equal b.value
  logLine s!"DUP {m}: {b.name}; typeExact={sameType}; proofExact={sameProof}; typeAlpha={a.type == b.type}; proofAlpha={a.value == b.value}"
  unless a.name == b.name && a.levelParams == b.levelParams && a.all == [a.name] &&
      b.all == [b.name] && sameType && sameProof do
    throw <| IO.userError s!"{m}: repeated theorem {b.name} differs or belongs to a mutual block"
  if ci.getUsedConstantsAsSet.contains ci.name then
    throw <| IO.userError s!"{m}: repeated theorem {ci.name} refers to itself"

/-- Replay the legacy project oleans in the receipt's topological order. -/
unsafe def main (args : List String) : IO Unit := do
  let preflight := args.head? == some "--preflight"
  let args := if preflight then args.drop 1 else args
  let mods := args.map String.toName
  unless mods.getLast? == some `EaLejepa do
    throw <| IO.userError "Expected ordered module names, ending with EaLejepa"
  initSearchPath (← findSysroot)
  let mut inputs : Array (Name × ModuleData) := #[]
  let mut externalImports : Array Import := #[]
  let mut closures : Std.HashMap Name NameSet := {}
  for m in mods do
    unless projectModule m && !closures.contains m do
      throw <| IO.userError s!"Unexpected or duplicate project module: {m}"
    let (md, _) ← readModuleData (← findOLean m)
    if md.isModule then
      throw <| IO.userError s!"{m}: expects a legacy olean containing all proofs"
    let mut ancestors : NameSet := {}
    for dep in md.imports do
      if projectModule dep.module then
        let some prior := closures[dep.module]? |
          throw <| IO.userError s!"{m}: missing or out-of-order project import {dep.module}"
        ancestors := (ancestors.insert dep.module) ++ prior
      else if !externalImports.contains dep then
        externalImports := externalImports.push dep
    closures := closures.insert m ancestors
    inputs := inputs.push (m, md)
  let some rootDeps := closures[`EaLejepa]? |
    throw <| IO.userError "Missing EaLejepa"
  for m in mods do
    unless m == `EaLejepa || rootDeps.contains m do
      throw <| IO.userError s!"{m}: outside the root's import closure"
  let mut first : Std.HashMap Name ConstantInfo := {}
  let mut owners : Std.HashMap Name NameSet := {}
  let mut occurrences := 0
  for (m, md) in inputs do
    unless md.constNames.size == md.constants.size do
      throw <| IO.userError s!"{m}: constant name and declaration counts differ"
    for n in md.constNames, ci in md.constants do
      unless n == ci.name do
        throw <| IO.userError s!"{m}: constant name {n} does not match {ci.name}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"{m}: project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"{m}: unsafe or partial declaration {n}"
      let whereFrom := owners.getD n {}
      if whereFrom.contains m then
        throw <| IO.userError s!"{m}: same name occurs twice within the module: {n}"
      if let some prev := first[n]? then
        checkRepeat m prev ci
      else
        first := first.insert n ci
      owners := owners.insert n (whereFrom.insert m)
      occurrences := occurrences + 1
  for (m, md) in inputs do
    let some ancestors := closures[m]? | throw <| IO.userError s!"Missing closure for {m}"
    for ci in md.constants do
      for used in ci.getUsedConstantsAsSet do
        if let some whereFrom := owners[used]? then
          unless whereFrom.contains m || whereFrom.toList.any (fun owner => ancestors.contains owner) do
            throw <| IO.userError s!"{m}: {ci.name} uses {used} outside its project import closure ({whereFrom.toList})"
  logLine s!"Preflight: {occurrences} occurrences; {first.size} distinct names; {occurrences - first.size} repeated occurrences; {mods.length} modules"
  if preflight then return
  logLine s!"Importing {externalImports.size} external imports once for {mods.length} project modules"
  let mut env ← importModules externalImports {} (trustLevel := 0) (loadExts := false)
  for n in env.header.moduleNames do
    if projectModule n then
      throw <| IO.userError s!"Project module already in the external environment: {n}"
  for (n, _) in first do
    if env.contains n then
      throw <| IO.userError s!"Project declaration already in the external environment: {n}"
  let mut checked : NameSet := {}
  let mut repeats := 0
  for (m, md) in inputs do
    -- Each source file has its own elaborator table of normalized private names.
    -- Carry over the checked kernel declarations, whose private names are qualified by module.
    env := (Environment.ofKernelEnv env.toKernelEnv).setMainModule m
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      let n := ci.name
      if checked.contains n then
        let .thmInfo thm := ci | throw <| IO.userError s!"Unexpected repeated non-theorem {n}"
        let alias := Name.num `_EETKernelReplayWitness repeats
        if first.contains alias || env.contains alias || decls.contains alias then
          throw <| IO.userError s!"Kernel replay witness name conflict: {alias}"
        decls := decls.insert alias (.thmInfo { thm with name := alias, all := [alias] })
        repeats := repeats + 1
      else
        if env.contains n then
          throw <| IO.userError s!"{m}: declaration already present before replay: {n}"
        decls := decls.insert n ci
      checked := checked.insert n
    env ← Environment.replay decls env
    for (n, _) in decls do
      unless env.contains n do
        throw <| IO.userError s!"{m}: declaration missing after replay: {n}"
    logLine s!"{m}: {md.constants.size} constants replayed OK; axioms=[]; unsafe/partial skipped=[]; missing=[]"
  unless checked.toList.length == first.size && repeats == occurrences - first.size do
    throw <| IO.userError "Mismatched replay coverage"
  logLine s!"Completed replay: {occurrences} occurrences; {first.size} distinct names; {repeats} fresh-name rechecks; {mods.length} modules"
