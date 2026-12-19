import Requirements.MeshRemoveRISCV64Equal
import Proofs.MeshRemoveRISCV64Begin
noncomputable section
namespace Libp2p.MeshRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



structure Entered (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  pc : t.regs.get? .PC = some c.child.base
  ra : t.regs.get? .x1 = some (c.base+20)
  sp : t.regs.get? .x2 = some c.frame
  cell : t.regs.get? .x10 = some c.cell
  topic : t.regs.get? .x11 = some c.topic
  now : t.regs.get? .x12 = some c.time
  scoring : t.regs.get? .x13 = some c.scoring
  mem : t.mem = (locals c p s).mem
  ctl : controls t = controls s

theorem enter (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (lead c) t ∧ Entered c p s t := by
  obtain ⟨t,init,⟨l,sp,mem,ctl⟩,cell,topic,now,scoring⟩ := beginCall e
  have ok : c.writable c.frame := .inl (.inl rfl)
  let m := storeAdvanced p c.base 2 t c.frame c.cell
  obtain ⟨h,l'⟩ := l.store (j:=3) (word:=c.cell) (ptr:=c.frame) (a:=c.frame) e
    (.Regidx 10) (.Regidx 2) 0 rfl ok (alignWrite e ok) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) (reg10 _ _ ((prepare_read (by decide)).trans cell)) rfl
  have r : Recorded c (event c.base 2 (some (c.frame,8))) t m := by
    apply h.recorded
    change event c.base 2 ((t.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [sp];simp
  have sp' : m.regs.get? .x2 = some c.frame := by simp (disch := decide) only [m,store_other,sp]
  have topic' : m.regs.get? .x11 = some c.topic := by simp (disch := decide) only [m,store_other,topic]
  have ok' : c.writable (c.frame+8) := .inl (.inr (.inl rfl))
  let n := storeAdvanced p c.base 3 m (c.frame+8) c.topic
  obtain ⟨h',l''⟩ := l'.store (j:=4) (word:=c.topic) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 11) (.Regidx 2) 8 rfl ok' (alignWrite e ok') rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp')) (reg11 _ _ ((prepare_read (by decide)).trans topic')) rfl
  have r' : Recorded c (event c.base 3 (some (c.frame+8,8))) m n := by
    apply h'.recorded
    change event c.base 3 ((m.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [sp']; rfl
  obtain ⟨jump,stable⟩ := transferChild e l''
  have j : Recorded c (event c.base 4) n (enterChild c.base n) := jump.recorded rfl
  refine ⟨_,init.append (r (r' (j (.done _)))),stable,read_put _ _ _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold enterChild
    rw [read_put_other _ _ _ _ (by decide), read_put,linkChild]
  all_goals try solve | simp (disch := decide) only [enterChild_other,n,m,store_other,sp,cell,topic,now,scoring]
  · exact storeEq (storeEq mem c.frame c.cell p) (c.frame+8) c.topic p
  · simp (disch := decide) only [controls,enterChild_other,n,m,store_other]
    exact ctl

end Libp2p.MeshRemove.RISCV64
