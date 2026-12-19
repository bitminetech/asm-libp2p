import Models.GossipPeerDownRISCV64Scan
import Proofs.GossipPeerDownVisit
import Proofs.GossipPeerDownRISCV64Restore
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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {cell topic count : Word} {row : Row} {plan : Plan}

def Suitable (c : Call) (cell topic : Word) (row : Row) (tr : ChildTrace) :=
  ∀ {p s t count}, Boundary c p s → Live c p s t 24 →
      Delta p c.owned s t → t.regs.get? .x2 = some c.frame →
      Slots c p t cell topic count → t.regs.get? .x10 = some cell →
      t.regs.get? .x11 = some topic → c.a.atRow cell topic row →
      Fields c.a (loadWord p t) cell topic row → active row → joined row →
      ∃ a b, Segment c.base c.caller t (prepareLeave c) a ∧
        MeshRemove.RISCV64.Complete (c.child cell topic row) p a tr.pre tr.body tr.post b ∧
        Live c p s b 27 ∧ b.regs.get? .x2 = some c.frame ∧ Delta p c.owned s b ∧
        Slots c p b cell topic count ∧
        agrees c.a (loadWord p b) (removed .riscv64 cell topic row (loadWord p t)) ∧
        controls b = flagsAfter row (controls t)

theorem available (c : Call) (cell topic : Word) (row : Row) :
    ∃ tr, Suitable c cell topic row tr := by
  obtain ⟨xs,ys,zs,h⟩ := called c cell topic row
  exact ⟨⟨xs,ys,zs⟩,h⟩

theorem slotsEqual (h : u.mem = t.mem) (k : Slots c p t cell topic count) :
    Slots c p u cell topic count := by
  constructor <;> rw [sameRead p h]
  exact k.link
  exact k.time
  exact k.cfg
  exact k.left
  exact k.cellAt
  exact k.topicAt

def Uniform (c : Call) (plan : Plan) :=
  ∀ cell topic row, Suitable c cell topic row (plan cell topic row)

theorem uniform (c : Call) : ∃ plan, Uniform c plan :=
  ⟨fun cell topic row => Classical.choose (available c cell topic row),
    fun cell topic row => Classical.choose_spec (available c cell topic row)⟩

end Libp2p.GossipPeerDown.RISCV64
