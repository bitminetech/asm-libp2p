import Models.RpcPartialRISCV64Events
import Models.RpcPartialRISCV64Decoder
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def fixedEvents (c : Call) := firstWordsEvents c ++ groupWordsEvents c
def putMetaEvents (c : Call) (f : Fields) := emptyMetadataEvents c ++
  (if f.metadata.size = 0 then [] else metadataOffsetEvents c)
def putMessageEvents (c : Call) (f : Fields) := emptyMessageEvents c ++
  (if (message c.a.q f (index c.a.q f)).size = 0 then [] else messageOffsetEvents c)
def storeEvents (c : Call) (f : Fields) :=
  fixedEvents c ++ putMetaEvents c f ++ messageSizeEvents c ++ putMessageEvents c f
def copyNameEvents (c : Call) (f : Fields) :=
  startNameEvents c ++ publishBytesEvents c (c.frame+208) (c.a.dest+88) (topic c.a.q f).length
def emitEvents (c : Call) (f : Fields) :=
  storeEvents c f ++ copyNameEvents c f ++ oneEvents c ++ acceptedEvents c ++ saveOutcomeEvents c
def ignoreEvents (c : Call) := zeroResultEvents c ++ saveOutcomeEvents c

end Libp2p.RpcPartial.RISCV64
