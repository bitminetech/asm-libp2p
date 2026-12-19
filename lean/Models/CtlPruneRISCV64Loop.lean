import Models.CtlPruneRISCV64Cases
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def parserTrace (c : Call) (pos : Nat) (xs : List PbNext.Label) := PbNext.RISCV64.events (c.scan pos) xs

/-- A finite decoder run alternates actual instruction segments with
    checked PbNext calls. The input bound provides the recursion budget. -/
def Decoding (c : Call) (p : Mapping) :
    Nat → Nat → Machine → Machine → List Observation → Prop
  | 0, _, _, _, _ => False
  | fuel+1, pos, s, u, es =>
    ∃ a b d xs, Segment c.base c.caller s (prepareEvents c) a ∧
      ScanRun c p pos a b xs ∧
      Segment c.base c.caller b (testEvents c) d ∧
      let r := PbNext.reference (next c.a.q pos)
      let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c
      if r.found = 1 then
        ∃ v tail, Segment c.base c.caller d (advanceEvents c ++ updateEvents c r) v ∧
          Decoding c p fuel (pos+r.next.toNat) v u tail ∧
          es = front ++ (advanceEvents c ++ updateEvents c r) ++ tail
      else u = d ∧ es = front

end Libp2p.CtlPrune.RISCV64
