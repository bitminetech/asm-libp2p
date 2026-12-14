import Reference.ShellMove

namespace Libp2p.ShellMove

theorem compact (before : Copy.Memory) (empty buffer used sent : Nat) (h : sent ≤ used) :
    Copy.runJob before (job used sent) empty buffer = (0, reference before buffer used sent) := by
  have room : used - sent ≤ used := Nat.sub_le _ _
  simp [Copy.runJob, Copy.resolve, job, Copy.withinExtent, h, room]
  rfl

end Libp2p.ShellMove
