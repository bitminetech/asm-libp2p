import Models.YamuxFrameHistory
import Models.YamuxFrameARM64Sites

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def IndexEnvironment (c : Call) (s : State) (before : States c.a) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → SlotIndexSite c t →
    before (project c.a t.mem) →
    t.mem.read64 (c.frame+88) = lookup c.a.q →
    StreamIndex.ARM64.Entry c.slotIndex t ∧ (t.mem.read64 (c.a.state+1312)).toNat = c.a.q.stream.stream.streams.offset

structure IndexRun (c : Call) (t u : State) : Prop where
  entry : StreamIndex.ARM64.Entry c.slotIndex t
  site : SlotIndexSite c t
  input : t.mem.read64 (c.frame+88) = lookup c.a.q
  ran : StreamIndex.ARM64.Run c.slotIndex t u

end Libp2p.YamuxFrame.ARM64
