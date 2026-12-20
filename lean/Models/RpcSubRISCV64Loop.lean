import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def prepareEvents (c : Call) := fieldArgsEvents c ++ nextFieldCallEvents c
def testEvents (c : Call) (r : PbNext.Response) :=
  fieldStatusEvents c ++ parsedEvents c ++ (if r.found = 0 then [] else malformedEvents c)

def advanceEvents (c : Call) := advanceFieldEvents c ++ fieldDataEvents c

def updateEvents (c : Call) (r : PbNext.Response) :=
  let key := r.key >>> 3
  let wire := r.key &&& 7
  optionsEvents c ++
  (if key = 2 then wrongWireEvents c ++
    (if wire = 2 then captureTopicEvents c ++ topicDoneEvents c else [])
  else nonScalarEvents c ++
    (if wire = 0 then partialOptionEvents c ++
      (if key = 1 then cancelEvents c ++ (if r.value = 0 then [] else setTrueEvents c) ++
        captureSubEvents c ++ subDoneEvents c
       else noOptionEvents c ++ (if r.value = 0 then [] else notRequestEvents c ++
        (if key = 3 then captureRequestEvents c ++ requestDoneEvents c else
          otherEvents c ++ (if key = 4 then captureSupportEvents c ++ supportDoneEvents c else []))))
     else []))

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

end Libp2p.RpcSub.RISCV64
