import EthLib.Networking.Noise
import Requirements.NoiseOut

namespace Libp2p.NoiseOut

/-- Link successful reservation of a complete handshake frame to pinned EthLib wire framing.
The connection's current occupancy and raw-prefix bookkeeping are local requirements. -/
theorem frame_length (message framed : ByteArray)
    (room : message.size + 2 ≤ capacity)
    (framing : EthLib.Networking.Noise.frame message = .ok framed) :
    framed.size = message.size + 2 := by
  have small : message.size ≤ 65535 := by
    unfold capacity at room
    omega
  simp only [EthLib.Networking.Noise.frame, if_pos small, Except.ok.injEq] at framing
  subst framed
  rw [ByteArray.size_append]
  change (EthLib.Base.ByteOrder.toBE 2 message.size).toArray.size + message.size = _
  simp [Nat.add_comm]

end Libp2p.NoiseOut
