import Lean.Meta.Basic
import Lean.Meta.AppBuilder
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms
import Proofs.Baseline

open Lean Meta

private def check (proofModule expectedModule theoremName requirements : Name)
    (placement : Option Name) : MetaM Unit := do
  let env ← getEnv
  let some proofOrigin := env.getModuleIdxFor? theoremName
    | throwError "missing theorem {theoremName}"
  let some expectedOrigin := env.getModuleIdxFor? requirements
    | throwError "missing requirements {requirements}"
  unless env.getModuleIdx? proofModule == some proofOrigin &&
      env.getModuleIdx? expectedModule == some expectedOrigin do
    throwError "unexpected declaration provider for {theoremName} or {requirements}"
  let .thmInfo declaration ← getConstInfo theoremName
    | throwError "{theoremName} must be a theorem"
  let .defnInfo _ ← getConstInfo requirements
    | throwError "{requirements} must be a definition"
  let expected := match placement with
    | none => mkApp (mkConst ``Discv5.Baseline.Equal) (mkConst requirements)
    | some name => mkForall `placement .instImplicit (mkConst name)
        (mkApp (mkConst ``Discv5.Baseline.Equal) (mkApp (mkConst requirements) (mkBVar 0)))
  unless declaration.levelParams.isEmpty do
    throwError "{theoremName} must instantiate the registered target"
  unless ← withTransparency .all <| isDefEq declaration.type expected do
    throwError "type of {theoremName} differs from the pinned statement"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let (_, closure) := ((CollectAxioms.collect theoremName).run env).run {}
  let axioms := closure.axioms
  let forbidden := axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty && allowed.all axioms.contains do
    throwError "{theoremName} does not have the exact allowed axiom closure: {axioms}"
  IO.println s!"AXIOMS PASS {theoremName}: {axioms}"

def main (args : List String) : IO Unit := do
  let [proofModule, expectedModule, theoremName, requirements, placement] := args
    | throw (IO.userError "usage: CheckEqual PROOF_MODULE EXPECTED_MODULE THEOREM REQUIREMENTS PLACEMENT_OR_DASH")
  let proofModule := proofModule.toName
  let expectedModule := expectedModule.toName
  let placement := if placement == "-" then none else some placement.toName
  initSearchPath (← findSysroot)
  -- Read declarations without executing candidate initializers.
  let env ← importModules #[{module := expectedModule}, {module := proofModule}] {} (loadExts := false)
  let _ ← (check proofModule expectedModule theoremName.toName requirements.toName placement).toIO
    {fileName := "CheckPreliminary", fileMap := default} {env}
