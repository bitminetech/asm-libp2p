import Models.ConnTeardownHistory
import Proofs.ConnTeardownBuffers

namespace Libp2p.ConnTeardown

variable {a : Args} {m n : Arm64.Memory} {f : States a}

theorem carry (h : f (project a m)) (u : Untouched a m n) : f (project a n) := by
  have same : project a n = project a m := funext fun x => u x.val x.property
  rw [same]
  exact h

theorem drainAppend {M : Type} (e : StreamKill.Request → M → M) (xs ys : List StreamKill.Request)
    (m : M) : drain e (xs ++ ys) m = drain e ys (drain e xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons r rs ih => exact ih _

end Libp2p.ConnTeardown
