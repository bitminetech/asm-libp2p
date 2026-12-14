import Reference.Copy

namespace Libp2p.ShellMoveAny

/-- The SEND action holds count payload bytes. The socket owns the destination buffer. -/
def job (capacity used count : Nat) : Copy.Job := ⟨0, count, capacity, 0, used, count⟩

def reference (before : Copy.Memory) (source buffer used count : Nat) : Copy.Memory :=
  fun a => if buffer + used ≤ a ∧ a < buffer + used + count
    then before (source + (a - (buffer + used)))
    else before a

end Libp2p.ShellMoveAny
