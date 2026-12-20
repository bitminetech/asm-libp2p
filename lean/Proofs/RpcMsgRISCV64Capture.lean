import Models.RpcMsgRISCV64Events
import Proofs.RpcMsgRISCV64Scratch
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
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
    (h : At c p s t (c.base+220))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y))
    (val53 : (view p t).read64 (c.frame+176) = v) :
    ∃ u, Segment c.base c.caller t (captureTopicEvents c) u ∧ At c p s u (c.base+236) ∧
      (view p u) = (((view p t).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
  let m55 := t
  have l55 : Live c p s m55 55 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p55_14 : m55.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p55_17 : m55.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ex55 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 55 m55) _ (.Regidx 14) (.Regidx 17) (.Regidx 14) .ADD (x) (y)
    (reg14 _ _ ((prepare_read (by decide)).trans p55_14)) (reg17 _ _ ((prepare_read (by decide)).trans p55_17)) (put14 _ _)
  let m56 := advanceRegister c.base 55 m55 .x14 ((x + y))
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x14 ((x + y)) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have p56_2 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p56_14 : m56.regs.get? .x14 = some ((x + y)) := by
    simp (disch := decide) only [m56,m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok56 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m57 := storeAdvanced p c.base 56 m56 (c.frame+120) ((x + y))
  obtain ⟨h56,l57⟩ := l56.store (j:=57) (ptr:=c.frame) (a:=c.frame+120) (word:=(x + y)) e
    (.Regidx 14) (.Regidx 2) 120 rfl ok56 (e.writeAligned _ ok56) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p56_2)) (reg14 _ _ ((prepare_read (by decide)).trans p56_14)) rfl
  have r56 : Recorded c (event c.base 56 (some (c.frame+120,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p56_2]; rfl
  have p57_2 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok57 : c.access (c.frame+176) 8 := ⟨rfl,(.inl ⟨176,by decide,by decide,by decide,rfl⟩)⟩
  have value57 : loadWord p m57 (c.frame+176) = v := by
    rw [readView]
    simp only [m57,m56,m55,kept_view,store_view e]
    rw [savedWord e _ (c.frame+120) (c.frame+176) _ ⟨120,by decide,by decide,by decide,rfl⟩ ⟨176,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val53
  let m58 := advanceRegister c.base 57 m57 .x17 (v)
  obtain ⟨h57,l58⟩ := l57.load (j:=58) (ptr:=c.frame) (a:=c.frame+176) (word:=v) e
    (.Regidx 2) (.Regidx 17) 176 .x17 id rfl ok57 (e.readAligned _ _ ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p57_2)) value57 put17 rfl (by decide) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+176,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map fun a => (a+176#64,8)) = _
    rw [p57_2]; rfl
  have p58_2 : m58.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m58,m57,m56,m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p58_17 : m58.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m58,m57,m56,m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok58 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m59 := storeAdvanced p c.base 58 m58 (c.frame+128) (v)
  obtain ⟨h58,l59⟩ := l58.store (j:=59) (ptr:=c.frame) (a:=c.frame+128) (word:=v) e
    (.Regidx 17) (.Regidx 2) 128 rfl ok58 (e.writeAligned _ ok58) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p58_2)) (reg17 _ _ ((prepare_read (by decide)).trans p58_17)) rfl
  have r58 : Recorded c (event c.base 58 (some (c.frame+128,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p58_2]; rfl
  have fr56 : Same c p s m56 := Same.advance h.frame c.base 55 .x14 ((x + y))
  have fr57 : Same c p s m57 := store_frame e fr56 ok56
  have fr58 : Same c p s m58 := Same.advance fr57 c.base 57 .x17 (v)
  have fr59 : Same c p s m59 := store_frame e fr58 ok58
  have mem : view p m59 = (((view p t).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
    simp only [m59,m58,m57,m56,m55,kept_view,store_view e]
  have saved : Slots c s (view p m59) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((x + y))) 128 (by decide) (by decide) (by decide) (v))
  refine ⟨m59,(r55 (r56 (r57 (r58 (.done _))))),⟨⟨l59.stable,fr59,saved⟩,l59.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m59,m58,m57,m56,m55,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


theorem captureData (e : Boundary c p s)
    (h : At c p s t (c.base+256))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y))
    (val61 : (view p t).read64 (c.frame+176) = v) :
    ∃ u, Segment c.base c.caller t (captureDataEvents c) u ∧ At c p s u (c.base+272) ∧
      (view p u) = (((view p t).write64 (c.frame+72) ((x + y))).write64 (c.frame+80) (v)) := by
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p64_14 : m64.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p64_17 : m64.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ex64 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 64 m64) _ (.Regidx 14) (.Regidx 17) (.Regidx 14) .ADD (x) (y)
    (reg14 _ _ ((prepare_read (by decide)).trans p64_14)) (reg17 _ _ ((prepare_read (by decide)).trans p64_17)) (put14 _ _)
  let m65 := advanceRegister c.base 64 m64 .x14 ((x + y))
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x14 ((x + y)) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have p65_2 : m65.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p65_14 : m65.regs.get? .x14 = some ((x + y)) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok65 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m66 := storeAdvanced p c.base 65 m65 (c.frame+72) ((x + y))
  obtain ⟨h65,l66⟩ := l65.store (j:=66) (ptr:=c.frame) (a:=c.frame+72) (word:=(x + y)) e
    (.Regidx 14) (.Regidx 2) 72 rfl ok65 (e.writeAligned _ ok65) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p65_2)) (reg14 _ _ ((prepare_read (by decide)).trans p65_14)) rfl
  have r65 : Recorded c (event c.base 65 (some (c.frame+72,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p65_2]; rfl
  have p66_2 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok66 : c.access (c.frame+176) 8 := ⟨rfl,(.inl ⟨176,by decide,by decide,by decide,rfl⟩)⟩
  have value66 : loadWord p m66 (c.frame+176) = v := by
    rw [readView]
    simp only [m66,m65,m64,kept_view,store_view e]
    rw [savedWord e _ (c.frame+72) (c.frame+176) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨176,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val61
  let m67 := advanceRegister c.base 66 m66 .x17 (v)
  obtain ⟨h66,l67⟩ := l66.load (j:=67) (ptr:=c.frame) (a:=c.frame+176) (word:=v) e
    (.Regidx 2) (.Regidx 17) 176 .x17 id rfl ok66 (e.readAligned _ _ ok66) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p66_2)) value66 put17 rfl (by decide) rfl
  have r66 : Recorded c (event c.base 66 (some (c.frame+176,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x2).map fun a => (a+176#64,8)) = _
    rw [p66_2]; rfl
  have p67_2 : m67.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have p67_17 : m67.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ok67 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m68 := storeAdvanced p c.base 67 m67 (c.frame+80) (v)
  obtain ⟨h67,l68⟩ := l67.store (j:=68) (ptr:=c.frame) (a:=c.frame+80) (word:=v) e
    (.Regidx 17) (.Regidx 2) 80 rfl ok67 (e.writeAligned _ ok67) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p67_2)) (reg17 _ _ ((prepare_read (by decide)).trans p67_17)) rfl
  have r67 : Recorded c (event c.base 67 (some (c.frame+80,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p67_2]; rfl
  have fr65 : Same c p s m65 := Same.advance h.frame c.base 64 .x14 ((x + y))
  have fr66 : Same c p s m66 := store_frame e fr65 ok65
  have fr67 : Same c p s m67 := Same.advance fr66 c.base 66 .x17 (v)
  have fr68 : Same c p s m68 := store_frame e fr67 ok67
  have mem : view p m68 = (((view p t).write64 (c.frame+72) ((x + y))).write64 (c.frame+80) (v)) := by
    simp only [m68,m67,m66,m65,m64,kept_view,store_view e]
  have saved : Slots c s (view p m68) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((x + y))) 80 (by decide) (by decide) (by decide) (v))
  refine ⟨m68,(r64 (r65 (r66 (r67 (.done _))))),⟨⟨l68.stable,fr68,saved⟩,l68.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


theorem markSigning (e : Boundary c p s)
    (h : At c p s t (c.base+284)) :
    ∃ u, Segment c.base c.caller t (markSigningEvents c) u ∧ At c p s u (c.base+292) ∧
      (view p u) = ((view p t).write64 (c.frame+88) ((1#64))) := by
  let m71 := t
  have l71 : Live c p s m71 71 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex71 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 71 m71) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 1
    rfl (put17 _ _)
  let m72 := advanceRegister c.base 71 m71 .x17 ((1#64))
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x17 ((1#64)) rfl (by decide) rfl ex71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have p72_2 : m72.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p72_17 : m72.regs.get? .x17 = some ((1#64)) := by
    simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok72 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m73 := storeAdvanced p c.base 72 m72 (c.frame+88) ((1#64))
  obtain ⟨h72,l73⟩ := l72.store (j:=73) (ptr:=c.frame) (a:=c.frame+88) (word:=(1#64)) e
    (.Regidx 17) (.Regidx 2) 88 rfl ok72 (e.writeAligned _ ok72) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p72_2)) (reg17 _ _ ((prepare_read (by decide)).trans p72_17)) rfl
  have r72 : Recorded c (event c.base 72 (some (c.frame+88,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p72_2]; rfl
  have fr72 : Same c p s m72 := Same.advance h.frame c.base 71 .x17 ((1#64))
  have fr73 : Same c p s m73 := store_frame e fr72 ok72
  have mem : view p m73 = ((view p t).write64 (c.frame+88) ((1#64))) := by
    simp only [m73,m72,m71,kept_view,store_view e]
  have saved : Slots c s (view p m73) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨m73,(r71 (r72 (.done _))),⟨⟨l73.stable,fr73,saved⟩,l73.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m73,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
