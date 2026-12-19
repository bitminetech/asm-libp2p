import Proofs.FanoutListRISCV64Stop
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem publish (e : Boundary c p s) (h : ReportAt c p s t) :
    ∃ u, Segment c.base c.caller t (publishEvents c) u ∧ ScanAt c p s u (c.base+228) ∧
      Ready c.a (view p u) ∧ Candidates.Transfer (view p u).read64 c.a.transfer (finalScan c.a.q) := by
  have args := h.data.restored e.geometry
  have slots := h.saved.restored e
  have w1 : c.writable (c.a.transfer) := .inr (.inr (.inr (.inl rfl)))
  have w2 : c.writable (c.a.transfer+16) := .inr (.inr (.inr (.inr (.inl rfl))))
  have w3 : c.writable (c.a.transfer+32) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  let m49 := t
  have l49 : Live c p s m49 49 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p49_2 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have ok49 : c.access (c.frame+48) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
  have value49 : loadWord p m49 (c.frame+48) = word c.a.q.count := by
    rw [readView]; exact h.saved.count
  let m50 := advanceRegister c.base 49 m49 .x5 (word c.a.q.count)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=c.frame) (a:=c.frame+48) (word:=word c.a.q.count) e
    (.Regidx 2) (.Regidx 5) 48 .x5 id rfl ok49 (e.readAligned _ _ ok49) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p49_2)) value49 put5 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (c.frame+48,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p49_2]; rfl
  have p50_12 : m50.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have p50_5 : m50.regs.get? .x5 = some (word c.a.q.count) := by
    simp (disch := decide) only [m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have ok50 : c.writable (c.a.transfer) := w1
  let m51 := storeAdvanced p c.base 50 m50 (c.a.transfer) (word c.a.q.count)
  obtain ⟨h50,l51⟩ := l50.store (j:=51) (ptr:=c.a.transfer) (a:=c.a.transfer) (word:=word c.a.q.count) e
    (.Regidx 5) (.Regidx 12) 0 rfl ok50 (e.writeAligned _ ok50) (by change c.a.transfer + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p50_12)) (reg5 _ _ ((prepare_read (by decide)).trans p50_5)) rfl
  have r50 : Recorded c (event c.base 50 (some (c.a.transfer,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p50_12]; simp
  have ex51 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 51 m51) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m52 := advanceRegister c.base 51 m51 .x5 (4)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x5 (4) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have p52_12 : m52.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m52,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have p52_5 : m52.regs.get? .x5 = some (4) := by
    simp (disch := decide) only [m52,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have ok52 : c.writable (c.a.transfer+16) := w2
  let m53 := storeAdvanced p c.base 52 m52 (c.a.transfer+16) (4)
  obtain ⟨h52,l53⟩ := l52.store (j:=53) (ptr:=c.a.transfer) (a:=c.a.transfer+16) (word:=4) e
    (.Regidx 5) (.Regidx 12) 16 rfl ok52 (e.writeAligned _ ok52) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p52_12)) (reg5 _ _ ((prepare_read (by decide)).trans p52_5)) rfl
  have r52 : Recorded c (event c.base 52 (some (c.a.transfer+16,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x12).map fun a => (a+16#64,8)) = _
    rw [p52_12]; rfl
  have ex53 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 53 m53) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4095
    rfl (put5 _ _)
  let m54 := advanceRegister c.base 53 m53 .x5 (-1)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x5 (-1) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_5 : m54.regs.get? .x5 = some (-1) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have ex54 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 54 m54) _ (.Regidx 5) (.Regidx 5) .SLLI (-1) 52
    (reg5 _ _ ((prepare_read (by decide)).trans p54_5)) (put5 _ _)
  let m55 := advanceRegister c.base 54 m54 .x5 (0xfff0000000000000)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x5 (0xfff0000000000000) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have p55_12 : m55.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have p55_5 : m55.regs.get? .x5 = some (0xfff0000000000000) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  have ok55 : c.writable (c.a.transfer+32) := w3
  let m56 := storeAdvanced p c.base 55 m55 (c.a.transfer+32) (0xfff0000000000000)
  obtain ⟨h55,l56⟩ := l55.store (j:=56) (ptr:=c.a.transfer) (a:=c.a.transfer+32) (word:=0xfff0000000000000) e
    (.Regidx 5) (.Regidx 12) 32 rfl ok55 (e.writeAligned _ ok55) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p55_12)) (reg5 _ _ ((prepare_read (by decide)).trans p55_5)) rfl
  have r55 : Recorded c (event c.base 55 (some (c.a.transfer+32,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x12).map fun a => (a+32#64,8)) = _
    rw [p55_12]; rfl
  obtain ⟨call,stable⟩ := transferReport e l56
  let u := enterReport c.base m56
  have frame : Same c p s u := ((h.frame.store e w1 (word c.a.q.count)).store e w2 4).store e w3 0xfff0000000000000
  have mem : view p u = restore c.a (view p t) := by
    change view p m56 = _
    simp only [m56,m55,m54,m53,m52,m51,m50,m49,store_view e,kept_view,restore]
  refine ⟨u,(r49 (r50 (r51 (r52 (r53 (r54 (r55 (call.recorded (data:=none) rfl (.done _))))))))),
    ⟨⟨stable,frame,by rw [mem]; exact slots⟩,?_,?_,?_,?_,?_,?_,?_⟩,by rw [mem]; exact args⟩
  · exact read_put _ _ _
  · simp (disch := decide) only [u,enterReport_other,m56,m55,m54,m53,m52,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]
  · unfold u enterReport
    rw [read_put_other _ _ _ _ (by decide),read_put,linkReport]
  all_goals simp (disch := decide) only [u,enterReport_other,m56,m55,m54,m53,m52,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.peers,h.column,h.list,id]

theorem report (e : Boundary c p s) (h : ReportAt c p s t) :
    ∃ u v, Segment c.base c.caller t (publishEvents c) u ∧ ScanRun c p (c.base+228) (finalScan c.a.q) u v ∧
      At c p s v (c.base+228) ∧ v.regs.get? .x10 = some 0#64 ∧ Output c.a (view p v).read64 (view p v).read32 := by
  obtain ⟨u,ran,entry,pre,hdr⟩ := publish e h
  obtain ⟨v,scan,atV,zero,away,count,items⟩ :=
    invokeScan e entry (.inr rfl) (.inr rfl) pre.inputs hdr
  exact ⟨u,v,ran,scan,atV,zero,pre.output e.geometry hdr away count items⟩

end Libp2p.FanoutList.RISCV64
