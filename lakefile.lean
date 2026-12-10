import Lake
open Lake DSL

package DeterministicSpectralRegularisation where
  version := v!"0.1.0"
  -- The build already parallelises across source files.
  weakLeanArgs := #["-j1"]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib SpectralRegularisation
lean_lib Ray where
  srcDir := "vendor/ray"
lean_lib OAI where
  srcDir := "vendor/fast-matrix"
lean_lib FixedPointTheorems where
  srcDir := "vendor/fast-matrix"

private structure ImportPlan where
  depths : Std.HashMap Lean.Name Nat := {}
  modules : Array (Nat × Module) := #[]
  deriving Inhabited

-- Direct imports are enough to compute a build order. Storing the full transitive
-- closure for each of the 8,000+ modules would itself consume substantial memory.
private partial def collectImports (mod : Module) (plan : ImportPlan)
    (visiting : Std.HashSet Lean.Name := {}) : FetchM ImportPlan := do
  if plan.depths.contains mod.name then return plan
  if visiting.contains mod.name then error s!"cyclic import of {mod.name}"
  let visiting := visiting.insert mod.name
  let mut plan := plan
  let mut depth := 0
  for dep in (← (← mod.imports.fetch).await) do
    if dep.pkg.keyName == mod.pkg.keyName then
      plan ← collectImports dep plan visiting
      depth := max depth (plan.depths[dep.name]! + 1)
  return { depths := plan.depths.insert mod.name depth, modules := plan.modules.push (depth, mod) }

-- Both entry points import the implementation. Give them the same prerequisite so
-- that a default build and Palomar's `lake build Solution` share the same limit.
target boundedProofImports pkg : Unit := do
  let mut plan : ImportPlan := {}
  for root in #[`Solution, `RootTheoremOneOnePaperOperationCostWork] do
    let some mod := pkg.findModule? root | error s!"unknown project module {root}"
    for dep in (← (← mod.imports.fetch).await) do
      if dep.pkg.keyName == pkg.keyName then
        plan ← collectImports dep plan
  let ordered := plan.modules.qsort (fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2.name.quickLt b.2.name))
  let batchSize := 4
  for start in [0:ordered.size:batchSize] do
    let mut batch := Job.nil
    for (_, mod) in ordered[start:min (start + batchSize) ordered.size] do
      batch := batch.mix (← mod.leanArts.fetch)
    discard batch.await
  return Job.nil

@[default_target] lean_lib Challenge
@[default_target] lean_lib Solution where
  needs := #[`@/boundedProofImports]
lean_lib RootTheoremOneOnePaperOperationCostWork where
  needs := #[`@/boundedProofImports]
@[default_target] lean_lib RootPaperIndexInstructionSemanticsWork
