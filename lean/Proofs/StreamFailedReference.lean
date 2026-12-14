import Reference.StreamFailed

namespace Libp2p.StreamFailed

theorem refinement : Refines := by
  intro M put state q before
  by_cases h : 32 ≤ q.extent - (q.offset + q.count) <;>
    simp [descriptor, status, update, fits, ShellConnEvent.status,
      ShellConnEvent.appendRecord, ShellConnEvent.dest, ShellConnEvent.record,
      ShellConnEvent.newCount, ShellConnEvent.Fits, ShellConnEvent.Request.room,
      ShellConnEvent.Request.length, ShellConnEvent.Request.cursor, h]

end Libp2p.StreamFailed
