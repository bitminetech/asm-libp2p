import Models.YamuxFrameHistory
import Models.YamuxFrameRISCV64Sites
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.resolve (c : Call) : StreamIndex.RISCV64.Call :=
  ⟨c.slotIndex,c.a.state,c.frame+88,c.frame+96,c.slotIndexRet,c.a.extent⟩

def IndexEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) :=
  ∀ t : Machine, Stable p s t → Same c p s t → SlotIndexSite c t →
    before (project c.a (view p t)) →
    (view p t).read64 (c.frame+88) = lookup c.a.q →
    StreamIndex.RISCV64.Entry c.resolve p t ∧ ((view p t).read64 (c.a.state+1312)).toNat = c.a.q.stream.stream.streams.offset

structure IndexRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : StreamIndex.RISCV64.Entry c.resolve p t
  site : SlotIndexSite c t
  input : (view p t).read64 (c.frame+88) = lookup c.a.q
  ran : StreamIndex.RISCV64.Run c.resolve t u

end Libp2p.YamuxFrame.RISCV64
