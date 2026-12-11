import Std

namespace Libp2p.BackoffSecs

/-- Whole seconds sent in the PRUNE backoff field. The addition here is in
natural numbers, independently of the size of the machine word. -/
def seconds (milliseconds : Nat) : Nat := (milliseconds + 999) / 1000

/-- The reference returns the least covering number of seconds, including zero. -/
theorem seconds_least (ms : Nat) :
    ms ≤ 1000 * seconds ms ∧ ∀ s, ms ≤ 1000 * s → seconds ms ≤ s := by
  unfold seconds
  constructor <;> omega

/-- The pinned leanp2p PRUNE conversion is the quotient alone. -/
theorem seconds_vs_floor (ms : Nat) :
    seconds ms = ms / 1000 + (if ms % 1000 = 0 then 0 else 1) := by
  unfold seconds
  split <;> omega

end Libp2p.BackoffSecs
