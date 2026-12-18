import Lean

/- The pinned SHA sources use finite enumerations over Fin or a natural
   with an explicit strict upper bound. Construct ordinary rcases proofs. -/
open Lean Elab Tactic Meta

open Lean.Parser.Tactic.Conv
macro "by_contra " h:ident : tactic => `(tactic| (apply Classical.byContradiction; intro $h:ident))
macro "conv_rhs" " => " s:conv : tactic => `(tactic| conv => rhs; $s)
macro "conv_lhs" " => " s:conv : tactic => `(tactic| conv => lhs; $s)

theorem congrArg₂ {α β γ : Sort _} (f : α → β → γ) {a b : α} {c d : β}
    (h : a = b) (k : c = d) : f a c = f b d := by cases h; cases k; rfl

theorem ite_apply {α β : Sort _} (p : Prop) [Decidable p] (f g : α → β) (x : α) :
    (if p then f else g) x = if p then f x else g x := by split <;> rfl

@[simp] theorem sha_failure {α : Type} : (failure : Option α) = none := rfl

@[simp] theorem sha_run_map {ε σ α β : Type} (f : α → β) (a : EStateM ε σ α) (s : σ) :
    (f <$> a : EStateM ε σ β).run s = match a.run s with
      | .ok x s' => .ok (f x) s'
      | .error e s' => .error e s' := by
  rw [← bind_pure_comp]
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a s <;> rfl

private def shaBound (v : Expr) : MetaM Nat := do
  for h in ← getLCtx do
    let t := h.type
    if (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``Nat.lt 2) &&
        t.appFn!.appArg! == v then
      if let some n ← getNatValue? (← whnf t.appArg!) then return n
  throwError "missing natural bound on {v}"

elab "interval_cases " x:ident : tactic => withMainContext do
  let f ← getFVarId x
  let t ← f.getType
  let n ← if t.isAppOfArity ``Fin 1 then do
    let some n ← getNatValue? (← whnf t.appArg!) | throwError "expected finite bound"
    evalTactic (← `(tactic| rcases ($x:ident) with ⟨$x:ident, upper⟩))
    pure n
  else shaBound (mkFVar f)
  unless 0 < n && n ≤ 128 do throwError "unexpected enumeration size {n}"
  let mut p ← `(term| $x = $(quote (n-1)))
  for k in [1:n] do p ← `(term| $x = $(quote (n-1-k)) ∨ $p)
  let pat := Array.replicate n (← `(rcasesPat| $(mkIdent `rfl):ident))
  evalTactic (← `(tactic| obtain $[$pat:rcasesPat]|* : $p := by omega))
