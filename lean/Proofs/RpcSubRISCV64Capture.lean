import Models.RpcSubRISCV64Events
import Proofs.RpcSubRISCV64Scratch
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem captureTopic (e : Boundary c p s)
    (h : At c p s t (c.base+216))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y))
    (val52 : (view p t).read64 (c.frame+176) = v) :
    ∃ u, Segment c.base c.caller t (captureTopicEvents c) u ∧ At c p s u (c.base+232) ∧
      (view p u) = (((view p t).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
  let m54 := t
  have l54 : Live c p s m54 54 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p54_14 : m54.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p54_17 : m54.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ex54 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 54 m54) _ (.Regidx 14) (.Regidx 17) (.Regidx 14) .ADD (x) (y)
    (reg14 _ _ ((prepare_read (by decide)).trans p54_14)) (reg17 _ _ ((prepare_read (by decide)).trans p54_17)) (put14 _ _)
  let m55 := advanceRegister c.base 54 m54 .x14 ((x + y))
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x14 ((x + y)) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have p55_2 : m55.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m55,m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p55_14 : m55.regs.get? .x14 = some ((x + y)) := by
    simp (disch := decide) only [m55,m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok55 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m56 := storeAdvanced p c.base 55 m55 (c.frame+120) ((x + y))
  obtain ⟨h55,l56⟩ := l55.store (j:=56) (ptr:=c.frame) (a:=c.frame+120) (word:=(x + y)) e
    (.Regidx 14) (.Regidx 2) 120 rfl ok55 (e.writeAligned _ ok55) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p55_2)) (reg14 _ _ ((prepare_read (by decide)).trans p55_14)) rfl
  have r55 : Recorded c (event c.base 55 (some (c.frame+120,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p55_2]; rfl
  have p56_2 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok56 : c.access (c.frame+176) 8 := ⟨rfl,(.inl ⟨176,by decide,by decide,by decide,rfl⟩)⟩
  have value56 : loadWord p m56 (c.frame+176) = v := by
    rw [readView]
    simp only [m56,m55,m54,kept_view,store_view e]
    rw [savedWord e _ (c.frame+120) (c.frame+176) _ ⟨120,by decide,by decide,by decide,rfl⟩ ⟨176,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val52
  let m57 := advanceRegister c.base 56 m56 .x17 (v)
  obtain ⟨h56,l57⟩ := l56.load (j:=57) (ptr:=c.frame) (a:=c.frame+176) (word:=v) e
    (.Regidx 2) (.Regidx 17) 176 .x17 id rfl ok56 (e.readAligned _ _ ok56) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p56_2)) value56 put17 rfl (by decide) rfl
  have r56 : Recorded c (event c.base 56 (some (c.frame+176,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x2).map fun a => (a+176#64,8)) = _
    rw [p56_2]; rfl
  have p57_2 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p57_17 : m57.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m57,m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok57 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m58 := storeAdvanced p c.base 57 m57 (c.frame+128) (v)
  obtain ⟨h57,l58⟩ := l57.store (j:=58) (ptr:=c.frame) (a:=c.frame+128) (word:=v) e
    (.Regidx 17) (.Regidx 2) 128 rfl ok57 (e.writeAligned _ ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p57_2)) (reg17 _ _ ((prepare_read (by decide)).trans p57_17)) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+128,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p57_2]; rfl
  have fr55 : Same c p s m55 := Same.advance h.frame c.base 54 .x14 ((x + y))
  have fr56 : Same c p s m56 := store_frame e fr55 ok55
  have fr57 : Same c p s m57 := Same.advance fr56 c.base 56 .x17 (v)
  have fr58 : Same c p s m58 := store_frame e fr57 ok57
  have mem : view p m58 = (((view p t).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
    simp only [m58,m57,m56,m55,m54,kept_view,store_view e]
  have saved : Slots c s (view p m58) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((x + y))) 128 (by decide) (by decide) (by decide) (v))
  refine ⟨m58,(r54 (r55 (r56 (r57 (.done _))))),⟨⟨l58.stable,fr58,saved⟩,l58.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m58,m57,m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


theorem setTrue (e : Boundary c p s)
    (h : At c p s t (c.base+252)) :
    ∃ u, Segment c.base c.caller t (setTrueEvents c) u ∧ At c p s u (c.base+256) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x17 = some ((1#64)) := by
  let m63 := t
  have l63 : Live c p s m63 63 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex63 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 63 m63) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 1
    rfl (put17 _ _)
  let m64 := advanceRegister c.base 63 m63 .x17 ((1#64))
  obtain ⟨h63,l64⟩ := l63.writeReg (j:=64) e .x17 ((1#64)) rfl (by decide) rfl ex63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  have fr64 : Same c p s m64 := Same.advance h.frame c.base 63 .x17 ((1#64))
  have mem : view p m64 = (view p t) := by
    simp only [m64,m63,kept_view,store_view e]
  have saved : Slots c s (view p m64) := by
    simp only [mem]
    exact h.saved
  refine ⟨m64,(r63 (.done _)),⟨⟨l64.stable,fr64,saved⟩,l64.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m64,m63,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem captureSub (e : Boundary c p s)
    (h : At c p s t (c.base+256))
    (in7 : t.regs.get? .x17 = some (x)) :
    ∃ u, Segment c.base c.caller t (captureSubEvents c) u ∧ At c p s u (c.base+260) ∧
      (view p u) = ((view p t).write64 (c.frame+72) (x)) := by
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p64_2 : m64.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]
  have p64_17 : m64.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]
  have ok64 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m65 := storeAdvanced p c.base 64 m64 (c.frame+72) (x)
  obtain ⟨h64,l65⟩ := l64.store (j:=65) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 17) (.Regidx 2) 72 rfl ok64 (e.writeAligned _ ok64) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p64_2)) (reg17 _ _ ((prepare_read (by decide)).trans p64_17)) rfl
  have r64 : Recorded c (event c.base 64 (some (c.frame+72,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p64_2]; rfl
  have fr65 : Same c p s m65 := store_frame e h.frame ok64
  have mem : view p m65 = ((view p t).write64 (c.frame+72) (x)) := by
    simp only [m65,m64,kept_view,store_view e]
  have saved : Slots c s (view p m65) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (x))
  refine ⟨m65,(r64 (.done _)),⟨⟨l65.stable,fr65,saved⟩,l65.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


theorem captureRequest (e : Boundary c p s)
    (h : At c p s t (c.base+276)) :
    ∃ u, Segment c.base c.caller t (captureRequestEvents c) u ∧ At c p s u (c.base+284) ∧
      (view p u) = ((view p t).write64 (c.frame+80) ((24#64))) := by
  let m69 := t
  have l69 : Live c p s m69 69 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 24
    rfl (put17 _ _)
  let m70 := advanceRegister c.base 69 m69 .x17 ((24#64))
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x17 ((24#64)) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have p70_2 : m70.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p70_17 : m70.regs.get? .x17 = some ((24#64)) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok70 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m71 := storeAdvanced p c.base 70 m70 (c.frame+80) ((24#64))
  obtain ⟨h70,l71⟩ := l70.store (j:=71) (ptr:=c.frame) (a:=c.frame+80) (word:=(24#64)) e
    (.Regidx 17) (.Regidx 2) 80 rfl ok70 (e.writeAligned _ ok70) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p70_2)) (reg17 _ _ ((prepare_read (by decide)).trans p70_17)) rfl
  have r70 : Recorded c (event c.base 70 (some (c.frame+80,8))) m70 m71 := by
    apply h70.recorded
    change event c.base 70 ((m70.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p70_2]; rfl
  have fr70 : Same c p s m70 := Same.advance h.frame c.base 69 .x17 ((24#64))
  have fr71 : Same c p s m71 := store_frame e fr70 ok70
  have mem : view p m71 = ((view p t).write64 (c.frame+80) ((24#64))) := by
    simp only [m71,m70,m69,kept_view,store_view e]
  have saved : Slots c s (view p m71) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 80 (by decide) (by decide) (by decide) ((24#64)))
  refine ⟨m71,(r69 (r70 (.done _))),⟨⟨l71.stable,fr71,saved⟩,l71.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m71,m70,m69,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem captureSupport (e : Boundary c p s)
    (h : At c p s t (c.base+296))
    (val71 : (view p t).read64 (c.frame+80) = x) :
    ∃ u, Segment c.base c.caller t (captureSupportEvents c) u ∧ At c p s u (c.base+308) ∧
      (view p u) = ((view p t).write64 (c.frame+80) ((x ||| 16))) := by
  let m74 := t
  have l74 : Live c p s m74 74 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p74_2 : m74.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok74 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value74 : loadWord p m74 (c.frame+80) = x := by
    rw [readView]
    simp only [m74,kept_view,store_view e]
    exact val71
  let m75 := advanceRegister c.base 74 m74 .x17 (x)
  obtain ⟨h74,l75⟩ := l74.load (j:=75) (ptr:=c.frame) (a:=c.frame+80) (word:=x) e
    (.Regidx 2) (.Regidx 17) 80 .x17 id rfl ok74 (e.readAligned _ _ ok74) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p74_2)) value74 put17 rfl (by decide) rfl
  have r74 : Recorded c (event c.base 74 (some (c.frame+80,8))) m74 m75 := by
    apply h74.recorded
    change event c.base 74 ((m74.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p74_2]; rfl
  have p75_17 : m75.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex75 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 75 m75) _ (.Regidx 17) (.Regidx 17) .ORI (x) 16
    (reg17 _ _ ((prepare_read (by decide)).trans p75_17)) (put17 _ _)
  let m76 := advanceRegister c.base 75 m75 .x17 ((x ||| 16))
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x17 ((x ||| 16)) rfl (by decide) rfl ex75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have p76_2 : m76.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m76,m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p76_17 : m76.regs.get? .x17 = some ((x ||| 16)) := by
    simp (disch := decide) only [m76,m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok76 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m77 := storeAdvanced p c.base 76 m76 (c.frame+80) ((x ||| 16))
  obtain ⟨h76,l77⟩ := l76.store (j:=77) (ptr:=c.frame) (a:=c.frame+80) (word:=(x ||| 16)) e
    (.Regidx 17) (.Regidx 2) 80 rfl ok76 (e.writeAligned _ ok76) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p76_2)) (reg17 _ _ ((prepare_read (by decide)).trans p76_17)) rfl
  have r76 : Recorded c (event c.base 76 (some (c.frame+80,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p76_2]; rfl
  have fr75 : Same c p s m75 := Same.advance h.frame c.base 74 .x17 (x)
  have fr76 : Same c p s m76 := Same.advance fr75 c.base 75 .x17 ((x ||| 16))
  have fr77 : Same c p s m77 := store_frame e fr76 ok76
  have mem : view p m77 = ((view p t).write64 (c.frame+80) ((x ||| 16))) := by
    simp only [m77,m76,m75,m74,kept_view,store_view e]
  have saved : Slots c s (view p m77) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 80 (by decide) (by decide) (by decide) ((x ||| 16)))
  refine ⟨m77,(r74 (r75 (r76 (.done _)))),⟨⟨l77.stable,fr77,saved⟩,l77.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m77,m76,m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
