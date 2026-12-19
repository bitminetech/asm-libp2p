import Models.CtlPruneX86_64Cases

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def parserEvent (c : Call) (pos : Nat) (n : Nat) (i : Fin 91) : Observation :=
  let read := match i.val with
    | 0 => some (c.io,8)
    | 2 => some (c.io+8,8)
    | 11 | 51 => some (PbNext.source (next c.a.q pos) (c.a.chunk pos)+word n,1)
    | 90 => some (c.frame-8,8)
    | _ => none
  let write := match i.val with
    | 83 => some (c.io,8)
    | 84 => some (c.io+8,8)
    | 85 => some (c.io+16,8)
    | 86 => some (c.io+24,8)
    | 87 => some (c.io+32,8)
    | 88 => some (c.io+40,8)
    | _ => none
  ⟨c.decoder+word PbNext.X86_64.offsets[i.val]!,PbNext.X86_64.instructions[i.val]!.len,read,write⟩

def parserTrace (c : Call) (pos : Nat) (xs : List PbNext.Label) :=
  PbNext.X86_64.startPath.map (parserEvent c pos 0) ++
  xs.flatMap (fun l => (PbNext.X86_64.path l.block).map (parserEvent c pos l.pos)) ++
  PbNext.X86_64.endPath.map (parserEvent c pos 0)

/-- A finite decoder run alternates actual instruction segments with
    checked PbNext calls. The input bound provides the recursion budget. -/
def Decoding (rights : Rights) (c : Call) :
    Nat → Nat → Cpu → Cpu → List Observation → Prop
  | 0, _, _, _, _ => False
  | fuel+1, pos, s, u, es =>
    ∃ a b d xs, Segment rights c.base s (prepareEvents c) a ∧
      ScanRun rights c pos a b xs ∧
      Segment rights c.base b (testEvents c) d ∧
      let r := PbNext.reference (next c.a.q pos)
      let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c
      if r.found = 1 then
        ∃ v tail, Segment rights c.base d (advanceEvents c ++ updateEvents c r) v ∧
          Decoding rights c fuel (pos+r.next.toNat) v u tail ∧
          es = front ++ (advanceEvents c ++ updateEvents c r) ++ tail
      else u = d ∧ es = front

end Libp2p.CtlPrune.X86_64
