import Lean

/- The SHA Sail port needs only dispatcher specialization at a known
   constructor. An unreduced match would retain unrelated platform axioms. -/
open Lean Elab Term Meta Tactic

elab "dsimp% " "only " "[" fn:ident "] " arg:term : term <= expected => do
  let syntaxTree ← `(tactic| dsimp only [$fn:ident])
  let e ← instantiateMVars (← elabTerm arg expected)
  let goal ← mkFreshExprMVar (mkConst ``True)
  let specialize : TacticM Expr := do
    let sc ← mkSimpContext syntaxTree (eraseLocal := false) (kind := .dsimp)
    let (body, _) ← Meta.dsimp e sc.ctx sc.simprocs
    return body
  let body ← specialize { elaborator := .anonymous } |>.run' { goals := [goal.mvarId!] }
  unless ← isDefEq e body do throwError "specialization changed the dispatcher"
  return body
