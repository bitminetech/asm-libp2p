import Proofs.GossipPeerDownRISCV64Nested
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {cell topic count : Word} {row : Row}

theorem called (c : Call) (cell topic : Word) (row : Row) :
    ∃ xs ys zs, ∀ {p s t count}, Boundary c p s → Live c p s t 24 →
      Delta p c.owned s t → t.regs.get? .x2 = some c.frame →
      Slots c p t cell topic count → t.regs.get? .x10 = some cell →
      t.regs.get? .x11 = some topic → c.a.atRow cell topic row →
      Fields c.a (loadWord p t) cell topic row → active row → joined row →
      ∃ a b, Segment c.base c.caller t (prepareLeave c) a ∧
        MeshRemove.RISCV64.Complete (c.child cell topic row) p a xs ys zs b ∧
        Live c p s b 27 ∧ b.regs.get? .x2 = some c.frame ∧ Delta p c.owned s b ∧
        Slots c p b cell topic count ∧
        agrees c.a (loadWord p b) (removed .riscv64 cell topic row (loadWord p t)) ∧
        controls b = flagsAfter row (controls t) := by
  obtain ⟨xs,ys,zs,check⟩ := MeshRemove.RISCV64.verified (c.child cell topic row)
  refine ⟨xs,ys,zs,?_⟩
  intro p s t count e live delta sp slots cellAt topicAt occ fields on yes
  obtain ⟨a,pre,stable,pc,lr,stack,cp,tp,time,cfg,mem,fp⟩ := callMesh e live sp slots cellAt topicAt
  have valid := ((e.geometry.valid _ _ _ occ).2.2 on).1 yes
  have buffers := e.geometry.layout _ _ _ occ
  have input : Fields c.a (loadWord p a) cell topic row := by rw [sameRead p mem];exact fields
  have entry := e.meshEnvironment _ _ _ _ occ stable (delta.same mem) pc lr stack cp tp time cfg
    e.frameAlign valid buffers input.mesh
  obtain ⟨b,h⟩ := check entry
  obtain ⟨chg,view⟩ := childResult e occ entry h.value
  have frame := (delta.same mem).chain chg changedOwned
  have kept : Slots c p a cell topic count := by
    constructor <;> rw [sameRead p mem]
    · exact slots.link
    · exact slots.time
    · exact slots.cfg
    · exact slots.left
    · exact slots.cellAt
    · exact slots.topicAt
  refine ⟨a,b,pre,h,⟨childStable stable h.abi.1,keepImage e frame (fun _ => id),h.abi.2.1⟩,
    h.abi.2.2.1,frame,slotFrame e chg kept,?_,?_⟩
  · rw [removed,if_pos yes,← sameRead p mem]
    exact view
  · rw [← fp]; exact h.value.2.2

end Libp2p.GossipPeerDown.RISCV64
