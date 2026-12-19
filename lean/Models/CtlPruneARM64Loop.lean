import Models.CtlPruneARM64Cases

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def parserEvent (c : Call) (pos : Nat) (n : Nat) (i : Fin 91) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.read (c.io) 8]
    | 2 => [.read (c.io+8) 8]
    | 11 | 51 => [.read (PbNext.source (next c.a.q pos) (c.a.chunk pos)+word n) 1]
    | 83 => [.write (c.io) 8]
    | 84 => [.write (c.io+8) 8]
    | 85 => [.write (c.io+16) 8]
    | 86 => [.write (c.io+24) 8]
    | 87 => [.write (c.io+32) 8]
    | 88 => [.write (c.io+40) 8]
    | _ => []
  (c.decoder+word (4*i.val),data)

def parserTrace (c : Call) (pos : Nat) (xs : List PbNext.Label) :=
  PbNext.ARM64.startPath.map (parserEvent c pos 0) ++
  xs.flatMap (fun l => (PbNext.ARM64.path l.block).map (parserEvent c pos l.pos)) ++
  PbNext.ARM64.endPath.map (parserEvent c pos 0)

/-- A finite decoder run alternates actual instruction segments with
    checked PbNext calls. The input bound provides the recursion budget. -/
def Decoding (c : Call) :
    Nat → Nat → State → State → List Observation → Prop
  | 0, _, _, _, _ => False
  | fuel+1, pos, s, u, es =>
    ∃ a b d xs, Segment c.base s (prepareEvents c) a ∧
      ScanRun c pos a b xs ∧
      Segment c.base b (testEvents c) d ∧
      let r := PbNext.reference (next c.a.q pos)
      let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c
      if r.found = 1 then
        ∃ v tail, Segment c.base d (advanceEvents c ++ updateEvents c r) v ∧
          Decoding c fuel (pos+r.next.toNat) v u tail ∧
          es = front ++ (advanceEvents c ++ updateEvents c r) ++ tail
      else u = d ∧ es = front

end Libp2p.CtlPrune.ARM64
