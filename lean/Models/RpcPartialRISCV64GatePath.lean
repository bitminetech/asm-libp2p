import Models.RpcPartialRISCV64Events
import Models.RpcPartialRISCV64Decoder
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def off (q : Request) := q.enabled = 0 ∨ q.capability &&& 64 = 0
instance (q : Request) : Decidable (off q) := by unfold off;infer_instance

def gateEvents (c : Call) :=
  leadEvents c ++ getConfigEvents c ++ disabledEvents c ++
    if c.a.q.enabled = 0 then [] else
      peerAddressEvents c ++ peerMaskEvents c ++ unsupportedEvents c ++
        if c.a.q.capability &&& 64 = 0 then [] else rememberPeerEvents c ++ emptyFieldsEvents c

def absent (f : Fields) := f.group.start = 0 ∨ f.topic.size = 0 ∨ 256 < f.topic.size
instance (f : Fields) : Decidable (absent f) := by unfold absent;infer_instance

def checkEvents (c : Call) (f : Fields) :=
  getGroupEvents c ++ absentGroupEvents c ++
    if f.group.start = 0 then [] else
      getSizeEvents c ++ emptyTopicEvents c ++
        if f.topic.size = 0 then [] else longTopicEvents c

end Libp2p.RpcPartial.RISCV64
