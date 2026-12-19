import Proofs.GossipPeerDownRISCV64Tests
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

variable {cell topic count : Word}

theorem callMesh (e : Boundary c p s) (l24 : Live c p s t 24)
    (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t cell topic count)
    (cellAt : t.regs.get? .x10 = some cell) (topicAt : t.regs.get? .x11 = some topic) :
    ∃ u, Segment c.base c.caller t (prepareLeave c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some (c.base+5760) ∧ u.regs.get? .x1 = some (c.base+108) ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some cell ∧
      u.regs.get? .x11 = some topic ∧ u.regs.get? .x12 = some c.a.time ∧
      u.regs.get? .x13 = some c.a.scoring ∧ u.mem = t.mem ∧ controls u = controls t := by
  let m24 := t
  have p24_2 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok24 : c.readable (c.frame+8) 8 := (canRead (.inl (.inl rfl)))
  have value24 : loadWord p m24 (c.frame+8) = c.a.time := by
    exact slots.time
  let m25 := advanceRegister c.base 24 m24 .x12 (c.a.time)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.frame) (a:=c.frame+8) (word:=c.a.time) e
    (.Regidx 2) (.Regidx 12) 8 .x12 id rfl ok24 (e.aligned _ ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p24_2)) value24 put12 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+8,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p24_2]; rfl
  have p25_2 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,m24,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok25 : c.readable (c.frame+16) 8 := (canRead (.inl (.inr (.inl rfl))))
  have value25 : loadWord p m25 (c.frame+16) = c.a.scoring := by
    exact slots.cfg
  let m26 := advanceRegister c.base 25 m25 .x13 (c.a.scoring)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.scoring) e
    (.Regidx 2) (.Regidx 13) 16 .x13 id rfl ok25 (e.aligned _ ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p25_2)) value25 put13 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+16,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p25_2]; rfl
  obtain ⟨jump,stable⟩ := transferMesh e l26
  have r26 : Recorded c (event c.base 26) m26 (enterMesh c.base m26) := jump.recorded rfl
  refine ⟨_,r24 (r25 (r26 (.done _))),stable,read_put _ _ _,?_,?_,?_,?_,?_,?_,rfl,?_⟩
  · rw [enterMesh,read_put_other _ _ _ _ (by decide),read_put,linkMesh]
  all_goals simp (disch := decide) only [enterMesh_other,controls,m26,m25,m24,
    advance_other,advance_known,sp,cellAt,topicAt]

end Libp2p.GossipPeerDown.RISCV64
