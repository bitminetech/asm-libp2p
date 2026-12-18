import Lean

/- Split only conditionals at the named hypothesis. The enclosing Option
   match in the trace argument must stay available for simplification. -/
open Lean Meta Elab Tactic

elab "sha_split_at " h:ident : tactic => withMainContext do
  let some (yes, no) ← splitIfLocalDecl? (← getMainGoal) (← getFVarId h)
    | throwError "no conditional in hypothesis"
  replaceMainGoal [yes, no]

macro "split_ifs " "at " h:ident : tactic => `(tactic| repeat' sha_split_at $h:ident)
