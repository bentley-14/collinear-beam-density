import CollinearScattering
import Solution
import Lean.Replay
import Lean.Util.CollectAxioms

/- Run with `lake env lean AuditAll.lean` from the lean directory. Replays every safe constant of
the project and of the vendored LeanEval proof of Theorem 1.1 of Maderna and Venturelli
(modules `Submission.*`, `Solution`, `ChallengeDeps`, vendor/leaneval_mv) in the kernel, on top of
Mathlib. -/
open Lean Elab Command

/-- The modules whose constants are replayed: the project and the vendored proof. -/
def audited (m : Name) : Bool :=
  Name.isPrefixOf `CollinearScattering m || Name.isPrefixOf `Submission m || m == `Solution ||
    m == `ChallengeDeps

run_cmd do
  let env ← getEnv
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut thms : Nat := 0
  let mut excluded : Array Name := #[]
  let mut moduleCount : Nat := 0
  let mut moduleNames : Array Name := #[]
  for modName in env.header.moduleNames do
    if audited modName then
      moduleCount := moduleCount + 1
      moduleNames := moduleNames.push modName
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless audited env.header.moduleNames[idx.toNat]! do continue
    if ci.isUnsafe || ci.isPartial then
      excluded := excluded.push name
      continue
    if let .axiomInfo _ := ci then throwError "project axiom: {name}"
    entries := entries.insert name ci
    if ci.isTheorem then thms := thms + 1
  if thms == 0 then throwError "no project theorems found"
  -- axioms: no project axiom (checked above); the axioms of the main theorems are listed by
  -- Axioms.lean (#print axioms), all of them propext, Classical.choice, Quot.sound.
  logInfo m!"Modules: {moduleCount}; safe project constants: {entries.size}; theorem constants: {thms}; unsafe or partial constants excluded: {excluded.size}"
  let base ← importModules #[{ module := `Mathlib }] {}
  let _ ← Lean.Environment.replay entries base
  logInfo m!"Kernel replay passed for {entries.size} project constants. Modules: {moduleNames}"
