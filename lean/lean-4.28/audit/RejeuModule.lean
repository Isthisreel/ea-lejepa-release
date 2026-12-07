import Lean
open Lean

/-!
# audit/RejeuModule.lean — replay of a module in the kernel (lean4checker style)

For a module `M` given as argument: we load `M` (trust level 0, no
extensions), isolate the constants declared in `M`, build an environment that
contains ONLY the imports of `M`, then the kernel re-checks every constant
(`Lean.Environment.replay`). The axioms encountered are listed. Run, from the
root, after `lake build`:

    bash scripts/rejeu_noyau.sh

or, for a single module: `lake env lean --run audit/RejeuModule.lean EaLejepa.Basic`.
Expected: every module "replayed OK", `missing=[]`, and `axioms=[]`.
This replay adds no confidence in Mathlib itself: it re-checks what THIS
repository declares, starting from an environment that does not yet contain it.
-/

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modName := args.head!.toName
  let full ← importModules #[{ module := modName }] {} (trustLevel := 0) (loadExts := false)
  let some idx := full.getModuleIdx? modName | throw <| IO.userError "unknown module"
  let imports := full.header.moduleData[idx.toNat]!.imports
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  let mut ax : Array Name := #[]
  let mut skipped : Array Name := #[]
  for (n, ci) in full.constants.map₁.toList do
    if full.getModuleIdxFor? n == some idx then
      newConsts := newConsts.insert n ci
      if ci matches .axiomInfo _ then ax := ax.push n
      if ci.isUnsafe || ci.isPartial then skipped := skipped.push n
  let base ← importModules (imports.map fun i => { module := i.module }) {} (trustLevel := 0) (loadExts := false)
  try
    let env' ← Lean.Environment.replay newConsts base
    let missing := newConsts.toList.filter (fun (n, _) => !(env'.contains n))
    IO.println s!"{modName}: {newConsts.size} constants replayed OK; axioms={ax.toList}; unsafe/partial skipped={skipped.toList}; missing={missing.map (·.1)}"
    return (0 : UInt32)
  catch e =>
    IO.println s!"{modName}: REPLAY FAILED: {e}"
    return (1 : UInt32)
