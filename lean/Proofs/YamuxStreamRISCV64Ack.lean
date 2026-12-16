import Proofs.YamuxStreamRISCV64Rows
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


open SeenFind (AtByte)


def acknowledged (c : Call) (p : Mapping) (m : Machine) :=
  storeWord p (storeWord p m (c.row+24) 4) (c.state+conn c.q+1536) (c.q.backlog+1)

theorem stepAck (e : Boundary c p s) {w : Machine} (l47 : Live c p s t 47)
    (mem : t.mem = w.mem) (sp : t.regs.get? .x2 = some c.frame)
    (slot : t.regs.get? .x13 = some (StreamNew.slot c.q.stream))
    (st : Delta p c.rest (spills c p s) w)
    (nz : StreamNew.slot c.q.stream ≠ 0)
    (co : loadWord p w (c.frame+64) = c.state+conn c.q)
    (inc : loadWord p w (c.frame+72) = c.q.backlog+1) :
    ∃ u, Segment c.base c.caller t (ackPath c) u ∧ Live c p s u 62 ∧
      u.mem = (acknowledged c p w).mem ∧ u.regs.get? .x2 = some c.frame := by
  let m47 := t
  have ptr47 : m47.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  have ok47 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (ok16 c)⟩
  have read47 : loadWord p m47 (c.frame+16) = c.state := by
    exact keep16 e (st.same mem)
  let m48 := advanceRegister c.base 47 m47 .x10 (c.state)
  obtain ⟨h47,l48⟩ := l47.load (j:=48) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok47 (alignRead e ok47) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr47))
    read47 put10 rfl (by decide) rfl
  have r47 : Recorded c (event c.base 47 (some (c.frame+16,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr47]; rfl
  have lhs48 : m48.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  have rhs48 : m48.regs.get? .x13 = some (StreamNew.slot c.q.stream) := by
    simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  have ex48 := Observed.RISCV64.execute_add (prepared c.base 48 m48) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs48)) (reg13 _ _ ((prepare_read (by decide)).trans rhs48)) (put13 _ _)
  let m49 := advanceRegister c.base 48 m48 .x13 (c.state + StreamNew.slot c.q.stream)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x13 (c.state + StreamNew.slot c.q.stream) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 0) (.Regidx 14) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 49 m49) = .ok 0#64 _ from rfl) (put14 _ _)
  let m50 := advanceRegister c.base 49 m49 .x14 (4#64)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x14 (4#64) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have ptr50 : m50.regs.get? .x13 = some (c.state+StreamNew.slot c.q.stream) := by
    simp (disch := decide) only [m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  have val50 : m50.regs.get? .x14 = some (4#64) := by
    simp (disch := decide) only [m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  let m51 := storeAdvanced p c.base 50 m50 (c.state+StreamNew.slot c.q.stream+24) (4#64)
  obtain ⟨h50,l51⟩ := l50.store (j:=51) (word:=4#64) (ptr:=c.state+StreamNew.slot c.q.stream) (a:=c.state+StreamNew.slot c.q.stream+24) e
    (.Regidx 14) (.Regidx 13) 24 rfl (rowW e nz 24 (by decide) (by decide)) (alignWrite e (rowW e nz 24 (by decide) (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr50))
    (reg14 _ _ ((prepare_read (by decide)).trans val50)) rfl
  have r50 : Recorded c (event c.base 50 (some (c.state+StreamNew.slot c.q.stream+24,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x13).map (fun y => (y + (24#64),8))) = _
    rw [ptr50]; rfl
  have eq51 : m51.mem = (storeWord p w (c.row+24) 4).mem := storeEq mem _ _ p
  have ptr51 : m51.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  have ok51 : c.readable (c.frame+64) 8  := ⟨rfl,.inl (ok64 c)⟩
  have read51 : loadWord p m51 (c.frame+64) = c.state+conn c.q := by
    exact (congrFun (sameRead p (t:=m51) eq51) _).trans ((beforeAck e nz 64 (by decide)).trans co)
  let m52 := advanceRegister c.base 51 m51 .x13 (c.state+conn c.q)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.frame) (a:=c.frame+64) (word:=c.state+conn c.q) e
    (.Regidx 2) (.Regidx 13) 64 .x13 id rfl ok51 (alignRead e ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put13 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+64,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr51]; rfl
  have ptr52 : m52.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  have ok52 : c.readable (c.frame+72) 8  := ⟨rfl,.inl (ok72 c)⟩
  have read52 : loadWord p m52 (c.frame+72) = c.q.backlog+1 := by
    exact (congrFun (sameRead p (t:=m52) eq51) _).trans ((beforeAck e nz 72 (by decide)).trans inc)
  let m53 := advanceRegister c.base 52 m52 .x14 (c.q.backlog+1)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=c.frame) (a:=c.frame+72) (word:=c.q.backlog+1) e
    (.Regidx 2) (.Regidx 14) 72 .x14 id rfl ok52 (alignRead e ok52) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr52))
    read52 put14 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.frame+72,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr52]; rfl
  have ptr53 : m53.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  have val53 : m53.regs.get? .x14 = some (c.q.backlog+1) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]
  let m54 := storeAdvanced p c.base 53 m53 (c.state+conn c.q+1536) (c.q.backlog+1)
  obtain ⟨h53,l54⟩ := l53.store (j:=54) (word:=c.q.backlog+1) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1536) e
    (.Regidx 14) (.Regidx 13) 1536 rfl (connW e 1536 (by decide) (by decide)) (alignWrite e (connW e 1536 (by decide) (by decide))) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr53))
    (reg14 _ _ ((prepare_read (by decide)).trans val53)) rfl
  have r53 : Recorded c (event c.base 53 (some (c.state+conn c.q+1536,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x13).map (fun y => (y + (1536#64),8))) = _
    rw [ptr53]; rfl
  let m55 := redirect c.base 54 62 m54
  obtain ⟨h54,l55⟩ := jump54 e l54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  exact ⟨m55,r47 (r48 (r49 (r50 (r51 (r52 (r53 (r54 (.done _)))))))),l55,storeEq eq51 _ _ p,by simp (disch := decide) only [m55,m54,m53,m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,slot,BitVec.add_zero]⟩

end Libp2p.YamuxStream.RISCV64
