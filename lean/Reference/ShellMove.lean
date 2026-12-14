import Reference.Copy

namespace Libp2p.ShellMove

/-- Flush has sent a prefix of the occupied part of one send buffer. -/
def job (used sent : Nat) : Copy.Job := ⟨1, 0, used, sent, 0, used - sent⟩

/-- Read the entire remaining suffix from the entry snapshot. -/
def reference (before : Copy.Memory) (buffer used sent : Nat) : Copy.Memory :=
  fun a => if buffer ≤ a ∧ a < buffer + (used - sent)
    then before (buffer + sent + (a - buffer))
    else before a

end Libp2p.ShellMove
