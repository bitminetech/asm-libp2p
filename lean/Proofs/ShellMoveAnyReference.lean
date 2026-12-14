import Reference.ShellMoveAny

namespace Libp2p.ShellMoveAny

theorem append_payload (before : Copy.Memory) (source buffer capacity used count : Nat)
    (fit : used + count ≤ capacity) :
    Copy.runJob before (job capacity used count) source buffer =
      (0, reference before source buffer used count) := by
  have inside : used ≤ capacity := by omega
  have room : count ≤ capacity - used := by omega
  simp [Copy.runJob, Copy.resolve, job, Copy.withinExtent, inside, room]
  rfl

end Libp2p.ShellMoveAny
