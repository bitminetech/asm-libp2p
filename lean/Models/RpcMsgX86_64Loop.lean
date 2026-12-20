import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


def prepareEvents (c : Call) := fieldArgsEvents c ++ nextFieldCallEvents c
def testEvents (c : Call) (r : PbNext.Response) :=
  fieldStatusEvents c ++ parsedEvents c ++ (if r.found = 0 then [] else malformedEvents c)

def advanceEvents (c : Call) := advanceFieldEvents c ++ fieldDataEvents c

def updateEvents (c : Call) (r : PbNext.Response) :=
  let key := r.key >>> 3
  let wire := r.key &&& 7
  optionsEvents c ++
  (if key = 4 then wrongWireEvents c ++
    (if wire = 2 then captureTopicEvents c ++ topicDoneEvents c else [])
  else signingEvents c ++
    (if key = 2 then wrongDataEvents c ++
      (if wire = 2 then captureDataEvents c ++ dataDoneEvents c else [])
    else extensionEvents c ++ (if 7 ≤ key then [] else markSigningEvents c ++ signDoneEvents c)))

def Decoding (rights : Rights) (c : Call) :
    Nat → Nat → Cpu → Cpu → List Observation → Prop
  | 0, _, _, _, _ => False
  | fuel+1, pos, s, u, es =>
    ∃ a b d xs, Segment rights c.base s (prepareEvents c) a ∧
      ScanRun rights c pos a b xs ∧
      Segment rights c.base b (testEvents c (reply c.a.q pos)) d ∧
      let r := PbNext.reference (current c.a.q pos)
      let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c (reply c.a.q pos)
      if r.found = 1 then
        ∃ v tail, Segment rights c.base d (advanceEvents c ++ updateEvents c r) v ∧
          Decoding rights c fuel (pos+r.next.toNat) v u tail ∧
          es = front ++ (advanceEvents c ++ updateEvents c r) ++ tail
      else u = d ∧ es = front

end Libp2p.RpcMsg.X86_64
