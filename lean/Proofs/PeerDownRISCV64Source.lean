import Proofs.PeerDownSource
import Proofs.PeerDownRISCV64Decision
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem sourceWords (e : Boundary c p s) (d : Delta p (staged c) s t) :
    Original c.a (loadWord p t) := by
  apply original e.geometry e.inputs
  intro x hx keep
  apply Delta.read e d stagedOwned ⟨rfl,.inr hx⟩
  intro b hit hb
  have fixed := keep b hit
  rcases fixed with ⟨inside,away⟩|input
  · rcases hb with (stack|edit)|action
    · exact (e.independent _ stack).1 inside
    · exact away edit
    · exact e.geometry.separate b inside action
  · have outside := e.geometry.privateRequest _ input
    rcases hb with (stack|edit)|action
    · exact (e.independent _ stack).2.1 input
    · exact outside.1 (childWithin e.geometry edit)
    · exact outside.2 action

end Libp2p.PeerDown.RISCV64
