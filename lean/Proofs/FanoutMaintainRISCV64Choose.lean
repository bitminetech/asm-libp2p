import Proofs.FanoutMaintainRISCV64Capacity
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem choose (e : Boundary c p s) (h : Capacity c p s t)
    (need : (retained c.a.q).length < goal c.a.q) :
    ∃ u, Segment c.base c.caller t (chooseEvents c) u ∧ ScanAt c p s u (c.base+268) ∧
      Choosing c.a (view p u) := by
  have pc := h.ipAt
  rw [if_pos need] at pc
  have loc : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have w2 : c.a.edit c.a.transfer := .inr (.inr (.inl rfl))
  have w3 : c.a.edit (c.a.transfer+16) := .inr (.inr (.inr (.inl rfl)))
  have w4 : c.a.edit (c.a.transfer+24) := .inr (.inr (.inr (.inr (.inl rfl))))
  have minus := deficitWord c.a.q need
  let m59 := t
  have l59 : Live c p s m59 59 := ⟨h.stable,loaded e h.frame,pc⟩
  have p59_5 : m59.regs.get? .x5 = some (word (goal c.a.q)) := by
    simp (disch := decide) only [m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have p59_15 : m59.regs.get? .x15 = some (word (retained c.a.q).length) := by
    simp (disch := decide) only [m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have ex59 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 59 m59) _ (.Regidx 5) (.Regidx 15) (.Regidx 5) .SUB (word (goal c.a.q)) (word (retained c.a.q).length)
    (reg5 _ _ ((prepare_read (by decide)).trans p59_5)) (reg15 _ _ ((prepare_read (by decide)).trans p59_15)) (put5 _ _)
  have sub : BehaviourPenalty.RISCV64.registerResult .SUB (word (goal c.a.q))
      (word (retained c.a.q).length) = word (deficit c.a.q) := minus
  rw [sub] at ex59
  let m60 := advanceRegister c.base 59 m59 .x5 (word (deficit c.a.q))
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x5 (word (deficit c.a.q)) rfl (by decide) rfl ex59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have p60_2 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have p60_5 : m60.regs.get? .x5 = some (word (deficit c.a.q)) := by
    simp (disch := decide) only [m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have ok60 : c.writable (c.frame+56) := (.inl loc)
  let m61 := storeAdvanced p c.base 60 m60 (c.frame+56) (word (deficit c.a.q))
  obtain ⟨h60,l61⟩ := l60.store (j:=61) (ptr:=c.frame) (a:=c.frame+56) (word:=word (deficit c.a.q)) e
    (.Regidx 5) (.Regidx 2) 56 rfl ok60 (e.writeAligned _ ok60) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p60_2)) (reg5 _ _ ((prepare_read (by decide)).trans p60_5)) rfl
  have r60 : Recorded c (event c.base 60 (some (c.frame+56,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p60_2]; rfl
  have mem : view p m61 = (view p t).write64 (c.frame+56) (word (deficit c.a.q)) := by
    simp only [m61,m60,m59,store_view e,kept_view]
  have s61 : Slots c s (view p m61) := by
    rw [mem]
    exact h.saved.adjust e _
  have d61 : Before c.a (view p m61) := by
    rw [mem]
    exact (localUntouched e (view p t) loc _).before e.geometry h.data
  have p61_2 : m61.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have ok61 : c.access (c.frame+48) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
  have value61 : loadWord p m61 (c.frame+48) = word c.a.q.count := by
    rw [readView];exact s61.count
  let m62 := advanceRegister c.base 61 m61 .x5 (word c.a.q.count)
  obtain ⟨h61,l62⟩ := l61.load (j:=62) (ptr:=c.frame) (a:=c.frame+48) (word:=word c.a.q.count) e
    (.Regidx 2) (.Regidx 5) 48 .x5 id rfl ok61 (e.readAligned _ _ ok61) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p61_2)) value61 put5 rfl (by decide) rfl
  have r61 : Recorded c (event c.base 61 (some (c.frame+48,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p61_2]; rfl
  have p62_12 : m62.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have p62_5 : m62.regs.get? .x5 = some (word c.a.q.count) := by
    simp (disch := decide) only [m62,m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have ok62 : c.writable (c.a.transfer) := (.inr w2)
  let m63 := storeAdvanced p c.base 62 m62 (c.a.transfer) (word c.a.q.count)
  obtain ⟨h62,l63⟩ := l62.store (j:=63) (ptr:=c.a.transfer) (a:=c.a.transfer) (word:=word c.a.q.count) e
    (.Regidx 5) (.Regidx 12) 0 rfl ok62 (e.writeAligned _ ok62) (by change c.a.transfer + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p62_12)) (reg5 _ _ ((prepare_read (by decide)).trans p62_5)) rfl
  have r62 : Recorded c (event c.base 62 (some (c.a.transfer,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p62_12]; simp
  have p63_12 : m63.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m63,m62,m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have ok63 : c.writable (c.a.transfer+16) := (.inr w3)
  let m64 := storeAdvanced p c.base 63 m63 (c.a.transfer+16) (0#64)
  obtain ⟨h63,l64⟩ := l63.store (j:=64) (ptr:=c.a.transfer) (a:=c.a.transfer+16) (word:=0#64) e
    (.Regidx 0) (.Regidx 12) 16 rfl ok63 (e.writeAligned _ ok63) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p63_12)) rfl rfl
  have r63 : Recorded c (event c.base 63 (some (c.a.transfer+16,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x12).map fun a => (a+16#64,8)) = _
    rw [p63_12]; rfl
  have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
    rfl (put5 _ _)
  let m65 := advanceRegister c.base 64 m64 .x5 (4#64)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (4#64) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have p65_12 : m65.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have p65_5 : m65.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.amount,h.stop,h.stack,h.transfer]
  have ok65 : c.writable (c.a.transfer+24) := (.inr w4)
  let m66 := storeAdvanced p c.base 65 m65 (c.a.transfer+24) (4#64)
  obtain ⟨h65,l66⟩ := l65.store (j:=66) (ptr:=c.a.transfer) (a:=c.a.transfer+24) (word:=4#64) e
    (.Regidx 5) (.Regidx 12) 24 rfl ok65 (e.writeAligned _ ok65) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p65_12)) (reg5 _ _ ((prepare_read (by decide)).trans p65_5)) rfl
  have r65 : Recorded c (event c.base 65 (some (c.a.transfer+24,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x12).map fun a => (a+24#64,8)) = _
    rw [p65_12]; rfl
  obtain ⟨call,stable⟩ := transferCollect e l66
  let u := enterCollect c.base m66
  have fr61 : Same c p s m61 :=
    store_frame (t:=m60) (b:=c.base) (i:=60) (v:=word (deficit c.a.q)) e h.frame ok60
  have fr63 : Same c p s m63 :=
    store_frame (t:=m62) (b:=c.base) (i:=62) (v:=word c.a.q.count) e fr61 ok62
  have fr64 : Same c p s m64 :=
    store_frame (t:=m63) (b:=c.base) (i:=63) (v:=0) e fr63 ok63
  have fr66 : Same c p s m66 :=
    store_frame (t:=m65) (b:=c.base) (i:=65) (v:=4) e fr64 ok65
  have next : view p u = refill c.a (view p m61) := by
    change view p m66 = _
    simp only [m66,m65,m64,m63,m62,kept_view,store_view e,refill]
    rfl
  have saved : Slots c s (view p u) := by
    rw [next]
    exact ((s61.edit e w2 _).edit e w3 _).edit e w4 _
  refine ⟨u,(r59 (r60 (r61 (r62 (r63 (r64 (r65 (call.recorded (data:=none) rfl (.done _))))))))),
    ⟨⟨stable,fr66,saved⟩,?_,?_,?_,?_,?_,?_,?_⟩,by rw [next];exact Before.choose e.geometry d61⟩
  · exact read_put _ _ _
  · simp (disch := decide) only [u,enterCollect_other,m66,m65,m64,m63,m62,m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · unfold u enterCollect
    rw [read_put_other _ _ _ _ (by decide),read_put,linkCollect]
  all_goals simp (disch := decide) only [u,enterCollect_other,m66,m65,m64,m63,m62,m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.peers,h.column,h.transfer,h.list]

theorem collect (e : Boundary c p s) (h : Capacity c p s t)
    (need : (retained c.a.q).length < goal c.a.q) :
    ∃ u v, Segment c.base c.caller t (chooseEvents c) u ∧ ScanRun c p (c.base+268) (initial c.a.q) u v ∧
      At c p s v (c.base+268) ∧ Collected c.a (view p v) := by
  obtain ⟨u,step,atU,data⟩ := choose e h need
  obtain ⟨v,run,atV,_,away,count,contents⟩ :=
    invokeScan e atU (.inl rfl) (.inl rfl) data.inputs data.transfer
  exact ⟨u,v,step,run,atV,data.scanned e.geometry away count contents⟩

end Libp2p.FanoutMaintain.RISCV64
