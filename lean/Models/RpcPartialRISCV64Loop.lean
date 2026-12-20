import Models.RpcPartialRISCV64Events
import Models.RpcPartialRISCV64Decoder
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def prepareEvents (c : Call) := fieldArgsEvents c ++ nextFieldCallEvents c
def testEvents (c : Call) (r : PbNext.Response) :=
  fieldStatusEvents c ++ parsedEvents c ++ (if r.found = 0 then [] else malformedEvents c)

def advanceEvents (c : Call) := advanceFieldEvents c ++ scalarEvents c

def updateEvents (c : Call) (r : PbNext.Response) :=
  let key := r.key >>> 3
  if r.key &&& 7 ≠ 2 then [] else
    bytesFieldEvents c ++ isTopicEvents c ++
    (if key = 1 then captureTopicEvents c ++ topicDoneEvents c else
      isGroupEvents c ++
      (if key = 2 then captureGroupEvents c ++ groupDoneEvents c else
        isMessageEvents c ++
        (if key = 3 then captureMessageEvents c ++ messageDoneEvents c else
          unknownEvents c ++
          (if key = 4 then captureMetadataEvents c ++ metadataDoneEvents c else []))))

def Decoding (c : Call) (p : Mapping) :
    Nat → Nat → Machine → Machine → List Observation → Prop
  | 0, _, _, _, _ => False
  | fuel+1, pos, s, u, es =>
    ∃ a b d xs, Segment c.base c.caller s (prepareEvents c) a ∧
      ScanRun c p pos a b xs ∧
      Segment c.base c.caller b (testEvents c (reply c.a.q pos)) d ∧
      let r := PbNext.reference (current c.a.q pos)
      let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c (reply c.a.q pos)
      if r.found = 1 then
        ∃ v tail, Segment c.base c.caller d (advanceEvents c ++ updateEvents c r) v ∧
          Decoding c p fuel (pos+r.next.toNat) v u tail ∧
          es = front ++ (advanceEvents c ++ updateEvents c r) ++ tail
      else u = d ∧ es = front

end Libp2p.RpcPartial.RISCV64
