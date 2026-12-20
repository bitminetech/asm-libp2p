import Models.YamuxFrameHistory
import Models.YamuxFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def IndexEnvironment (c : Call) (s : Cpu) (before : States c.a) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → SlotIndexSite c t →
    before (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 (c.frame+88) = lookup c.a.q →
    StreamIndex.X86_64.Entry c.slotIndex t ∧ ((byteView t.mem).read64 (c.a.state+1312)).toNat = c.a.q.stream.stream.streams.offset

structure IndexRun (c : Call) (t u : Cpu) : Prop where
  entry : StreamIndex.X86_64.Entry c.slotIndex t
  site : SlotIndexSite c t
  input : (byteView t.mem).read64 (c.frame+88) = lookup c.a.q
  ran : StreamIndex.X86_64.Run c.slotIndex t u

end Libp2p.YamuxFrame.X86_64
