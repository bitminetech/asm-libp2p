import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def gateEvents (c : Call) :=
  leadEvents c ++ peerAddressEvents c ++ rememberPeerEvents c ++ emptyFieldsEvents c

def absent (f : Fields) := f.topic.size = 0 ∨ 256 < f.topic.size
instance (f : Fields) : Decidable (absent f) := by unfold absent;infer_instance

def checkEvents (c : Call) (f : Fields) :=
  getSizeEvents c ++ emptyTopicEvents c ++
        if f.topic.size = 0 then [] else longTopicEvents c

end Libp2p.RpcSub.RISCV64
