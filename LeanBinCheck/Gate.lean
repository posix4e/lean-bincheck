import Lean
import LeanBinCheck.Manifest
import LeanBinCheck.Doit
import LeanBinCheck.Binary
import LeanBinCheck.Audit

/-!
# Hygiene Axiom Gate (`#assert_axioms` / `#assert_all_axioms`)

This gate says nothing about whether the analyzer is sound (it has no soundness
theorem; see `Audit.lean`, Section 4). It only mechanically verifies at compile time that every declaration in the pure core modules
(`LeanBinCheck.Manifest`, `LeanBinCheck.Doit`, `LeanBinCheck.Binary`, `LeanBinCheck.Audit`):
- depends ONLY on standard Lean foundational axioms (`propext`, `Quot.sound`, `Classical.choice`),
  rejecting `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and any custom axioms;
- contains ZERO `unsafe` definitions (which also rejects `partial`);
- contains ZERO `@[extern]` declarations;
- contains ZERO `@[implemented_by]` overrides.
-/

namespace LeanBinCheck.Gate

open Lean Lean.Elab.Command

private def allowedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

private def checkDeclHygiene (env : Environment) (declName : Name) (ci : ConstantInfo) : CommandElabM (Option String) := do
  if ci.isUnsafe then
    return some s!"{declName}: uses `unsafe` (or `partial`)"
  if Lean.isExtern env declName then
    return some s!"{declName}: uses `@[extern]`"
  if let some impl := Lean.Compiler.getImplementedBy? env declName then
    return some s!"{declName}: uses `@[implemented_by {impl}]`"
  let axioms ← Lean.collectAxioms declName
  let bad := axioms.filter (fun ax => !allowedAxioms.contains ax)
  if !bad.isEmpty then
    return some s!"{declName}: forbidden axiom(s) {bad.toList}"
  return none

/-- `#assert_axioms <decl>` fails elaboration if `<decl>` uses `sorryAx`, extra axioms,
    `unsafe`, `@[extern]`, or `@[implemented_by]`. -/
elab "#assert_axioms " id:ident : command => do
  let env ← getEnv
  let declName ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let some ci := env.find? declName
    | throwError "declaration `{declName}` not found"
  if let some err ← checkDeclHygiene env declName ci then
    throwError "axiom gate failed: {err}"

/-- `#assert_all_axioms <Prefix>` fails elaboration if ANY declaration in any imported module
    whose name begins with `<Prefix>` (e.g., `LeanBinCheck.Manifest`, `LeanBinCheck.Doit`,
    `LeanBinCheck.Audit`) uses `sorryAx`, extra axioms, `unsafe`, `@[extern]`, or `@[implemented_by]`. -/
elab "#assert_all_axioms " ns:ident : command => do
  let env ← getEnv
  let prefixName := ns.getId
  let modNames := env.header.moduleNames
  let mut checked : Nat := 0
  let mut failures : Array String := #[]
  for (declName, ci) in env.constants.map₁.toList do
    if let some modIdx := env.getModuleIdxFor? declName then
      if h : modIdx.toNat < modNames.size then
        let modName := modNames[modIdx.toNat]
        if prefixName.isPrefixOf modName then
          checked := checked + 1
          if let some err ← checkDeclHygiene env declName ci then
            failures := failures.push s!"[{modName}] {err}"
  if checked == 0 then
    throwError "axiom gate failed: no declarations found under module prefix `{prefixName}`"
  if !failures.isEmpty then
    let report := String.intercalate "\n  - " failures.toList
    throwError "axiom gate failed ({failures.size} violation(s) across {checked} declarations under `{prefixName}`):\n  - {report}"

-- Enforce axioms and hygiene on the opcode-allowlist classification facts:
#assert_axioms LeanBinCheck.Doit.doitX86_rejects_div_lock_simd
#assert_axioms LeanBinCheck.Doit.doitX86_rejects_non_doit_scalar
#assert_axioms LeanBinCheck.Doit.doitX86_accepts_2026_02_23_additions
#assert_axioms LeanBinCheck.Doit.ditArm64_rejects_udiv_atomic_neon
#assert_axioms LeanBinCheck.Doit.ditArm64_rejects_non_dit_structural
#assert_axioms LeanBinCheck.Doit.ditArm64_accepts_2026_09_additions
#assert_axioms LeanBinCheck.Doit.structural_disjoint_vendor_lists
#assert_axioms LeanBinCheck.Doit.doitX86_implies_not_div_atomic_simd
#assert_axioms LeanBinCheck.Doit.ditArm64_implies_not_div_atomic_simd

-- Enforce full module-wide hygiene across Manifest, Doit, and Audit:
#assert_all_axioms LeanBinCheck

end LeanBinCheck.Gate
