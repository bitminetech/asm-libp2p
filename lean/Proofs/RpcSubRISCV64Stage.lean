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

theorem getSize (e : Boundary c p s)
    (h : At c p s t (c.base+312))
    (val76 : (view p t).read64 (c.frame+128) = x) :
    ∃ u, Segment c.base c.caller t (getSizeEvents c) u ∧ At c p s u (c.base+316) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some (x) := by
  let m78 := t
  have l78 : Live c p s m78 78 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p78_2 : m78.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok78 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value78 : loadWord p m78 (c.frame+128) = x := by
    rw [readView]
    simp only [m78,kept_view,store_view e]
    exact val76
  let m79 := advanceRegister c.base 78 m78 .x16 (x)
  obtain ⟨h78,l79⟩ := l78.load (j:=79) (ptr:=c.frame) (a:=c.frame+128) (word:=x) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok78 (e.readAligned _ _ ok78) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p78_2)) value78 put16 rfl (by decide) rfl
  have r78 : Recorded c (event c.base 78 (some (c.frame+128,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p78_2]; rfl
  have fr79 : Same c p s m79 := Same.advance h.frame c.base 78 .x16 (x)
  have mem : view p m79 = (view p t) := by
    simp only [m79,m78,kept_view,store_view e]
  have saved : Slots c s (view p m79) := by
    simp only [mem]
    exact h.saved
  refine ⟨m79,(r78 (.done _)),⟨⟨l79.stable,fr79,saved⟩,l79.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem startTopic (e : Boundary c p s)
    (h : At c p s t (c.base+328))
    (in6 : t.regs.get? .x16 = some (x))
    (val80 : (view p t).read64 (c.frame+120) = y) :
    ∃ u, Segment c.base c.caller t (startTopicEvents c) u ∧ At c p s u (c.base+348) ∧
      (view p u) = ((view p t).write64 (c.frame+192) (x)) ∧
      u.regs.get? .x14 = some ((c.a.state + y)) ∧
      u.regs.get? .x15 = some (c.frame+208) ∧
      u.regs.get? .x16 = some (x) := by
  let m82 := t
  have l82 : Live c p s m82 82 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p82_2 : m82.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok82 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value82 : loadWord p m82 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m82,kept_view,store_view e]
    exact h.saved.state
  let m83 := advanceRegister c.base 82 m82 .x14 (c.a.state)
  obtain ⟨h82,l83⟩ := l82.load (j:=83) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 14) 16 .x14 id rfl ok82 (e.readAligned _ _ ok82) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p82_2)) value82 put14 rfl (by decide) rfl
  have r82 : Recorded c (event c.base 82 (some (c.frame+16,8))) m82 m83 := by
    apply h82.recorded
    change event c.base 82 ((m82.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p82_2]; rfl
  have p83_2 : m83.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m83,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok83 : c.access (c.frame+120) 8 := ⟨rfl,(.inl ⟨120,by decide,by decide,by decide,rfl⟩)⟩
  have value83 : loadWord p m83 (c.frame+120) = y := by
    rw [readView]
    simp only [m83,m82,kept_view,store_view e]
    exact val80
  let m84 := advanceRegister c.base 83 m83 .x15 (y)
  obtain ⟨h83,l84⟩ := l83.load (j:=84) (ptr:=c.frame) (a:=c.frame+120) (word:=y) e
    (.Regidx 2) (.Regidx 15) 120 .x15 id rfl ok83 (e.readAligned _ _ ok83) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p83_2)) value83 put15 rfl (by decide) rfl
  have r83 : Recorded c (event c.base 83 (some (c.frame+120,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p83_2]; rfl
  have p84_14 : m84.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m84,m83,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have p84_15 : m84.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m84,m83,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ex84 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 84 m84) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .ADD (c.a.state) (y)
    (reg14 _ _ ((prepare_read (by decide)).trans p84_14)) (reg15 _ _ ((prepare_read (by decide)).trans p84_15)) (put14 _ _)
  let m85 := advanceRegister c.base 84 m84 .x14 ((c.a.state + y))
  obtain ⟨h84,l85⟩ := l84.writeReg (j:=85) e .x14 ((c.a.state + y)) rfl (by decide) rfl ex84
  have r84 : Recorded c (event c.base 84) m84 m85 := h84.recorded rfl
  have p85_2 : m85.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m85,m84,m83,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ex85 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 85 m85) _ (.Regidx 2) (.Regidx 15) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p85_2)) (put15 _ _)
  let m86 := advanceRegister c.base 85 m85 .x15 (c.frame+208)
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x15 (c.frame+208) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have p86_2 : m86.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have p86_16 : m86.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok86 : c.writable (c.frame+192) := (.inl ⟨192,by decide,by decide,by decide,rfl⟩)
  let m87 := storeAdvanced p c.base 86 m86 (c.frame+192) (x)
  obtain ⟨h86,l87⟩ := l86.store (j:=87) (ptr:=c.frame) (a:=c.frame+192) (word:=x) e
    (.Regidx 16) (.Regidx 2) 192 rfl ok86 (e.writeAligned _ ok86) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p86_2)) (reg16 _ _ ((prepare_read (by decide)).trans p86_16)) rfl
  have r86 : Recorded c (event c.base 86 (some (c.frame+192,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x2).map fun a => (a+192#64,8)) = _
    rw [p86_2]; rfl
  have fr83 : Same c p s m83 := Same.advance h.frame c.base 82 .x14 (c.a.state)
  have fr84 : Same c p s m84 := Same.advance fr83 c.base 83 .x15 (y)
  have fr85 : Same c p s m85 := Same.advance fr84 c.base 84 .x14 ((c.a.state + y))
  have fr86 : Same c p s m86 := Same.advance fr85 c.base 85 .x15 (c.frame+208)
  have fr87 : Same c p s m87 := store_frame e fr86 ok86
  have mem : view p m87 = ((view p t).write64 (c.frame+192) (x)) := by
    simp only [m87,m86,m85,m84,m83,m82,kept_view,store_view e]
  have saved : Slots c s (view p m87) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 192 (by decide) (by decide) (by decide) (x))
  refine ⟨m87,(r82 (r83 (r84 (r85 (r86 (.done _)))))),⟨⟨l87.stable,fr87,saved⟩,l87.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m87,m86,m85,m84,m83,m82,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem hashArgs (e : Boundary c p s)
    (h : At c p s t (c.base+372)) :
    ∃ u, Segment c.base c.caller t (hashArgsEvents c) u ∧ At c p s u (c.base+384) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.frame+208) ∧
      u.regs.get? .x11 = some (c.frame+192) ∧
      u.regs.get? .x12 = some (c.frame+200) := by
  let m93 := t
  have l93 : Live c p s m93 93 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p93_2 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex93 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 93 m93) _ (.Regidx 2) (.Regidx 10) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p93_2)) (put10 _ _)
  let m94 := advanceRegister c.base 93 m93 .x10 (c.frame+208)
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x10 (c.frame+208) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have p94_2 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex94 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 94 m94) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 192
    (read_x2 _ _ ((prepare_read (by decide)).trans p94_2)) (put11 _ _)
  let m95 := advanceRegister c.base 94 m94 .x11 (c.frame+192)
  obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x11 (c.frame+192) rfl (by decide) rfl ex94
  have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
  have p95_2 : m95.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m95,m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex95 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 95 m95) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 200
    (read_x2 _ _ ((prepare_read (by decide)).trans p95_2)) (put12 _ _)
  let m96 := advanceRegister c.base 95 m95 .x12 (c.frame+200)
  obtain ⟨h95,l96⟩ := l95.writeReg (j:=96) e .x12 (c.frame+200) rfl (by decide) rfl ex95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  have fr94 : Same c p s m94 := Same.advance h.frame c.base 93 .x10 (c.frame+208)
  have fr95 : Same c p s m95 := Same.advance fr94 c.base 94 .x11 (c.frame+192)
  have fr96 : Same c p s m96 := Same.advance fr95 c.base 95 .x12 (c.frame+200)
  have mem : view p m96 = (view p t) := by
    simp only [m96,m95,m94,m93,kept_view,store_view e]
  have saved : Slots c s (view p m96) := by
    simp only [mem]
    exact h.saved
  refine ⟨m96,(r93 (r94 (r95 (.done _)))),⟨⟨l96.stable,fr96,saved⟩,l96.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m96,m95,m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem findArgs (e : Boundary c p s)
    (h : At c p s t (c.base+388)) :
    ∃ u, Segment c.base c.caller t (findArgsEvents c) u ∧ At c p s u (c.base+400) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+192) ∧
      u.regs.get? .x12 = some (c.frame+464) := by
  let m97 := t
  have l97 : Live c p s m97 97 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p97_2 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok97 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value97 : loadWord p m97 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m97,kept_view,store_view e]
    exact h.saved.state
  let m98 := advanceRegister c.base 97 m97 .x10 (c.a.state)
  obtain ⟨h97,l98⟩ := l97.load (j:=98) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok97 (e.readAligned _ _ ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p97_2)) value97 put10 rfl (by decide) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+16,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p97_2]; rfl
  have p98_2 : m98.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex98 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 98 m98) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 192
    (read_x2 _ _ ((prepare_read (by decide)).trans p98_2)) (put11 _ _)
  let m99 := advanceRegister c.base 98 m98 .x11 (c.frame+192)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x11 (c.frame+192) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have p99_2 : m99.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex99 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 99 m99) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 464
    (read_x2 _ _ ((prepare_read (by decide)).trans p99_2)) (put12 _ _)
  let m100 := advanceRegister c.base 99 m99 .x12 (c.frame+464)
  obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x12 (c.frame+464) rfl (by decide) rfl ex99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  have fr98 : Same c p s m98 := Same.advance h.frame c.base 97 .x10 (c.a.state)
  have fr99 : Same c p s m99 := Same.advance fr98 c.base 98 .x11 (c.frame+192)
  have fr100 : Same c p s m100 := Same.advance fr99 c.base 99 .x12 (c.frame+464)
  have mem : view p m100 = (view p t) := by
    simp only [m100,m99,m98,m97,kept_view,store_view e]
  have saved : Slots c s (view p m100) := by
    simp only [mem]
    exact h.saved
  refine ⟨m100,(r97 (r98 (r99 (.done _)))),⟨⟨l100.stable,fr100,saved⟩,l100.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m100,m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem getIndex (e : Boundary c p s)
    (h : At c p s t (c.base+404))
    (val99 : (view p t).read64 (c.frame+464) = x) :
    ∃ u, Segment c.base c.caller t (getIndexEvents c) u ∧ At c p s u (c.base+408) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m101 := t
  have l101 : Live c p s m101 101 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p101_2 : m101.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok101 : c.access (c.frame+464) 8 := ⟨rfl,(.inl ⟨464,by decide,by decide,by decide,rfl⟩)⟩
  have value101 : loadWord p m101 (c.frame+464) = x := by
    rw [readView]
    simp only [m101,kept_view,store_view e]
    exact val99
  let m102 := advanceRegister c.base 101 m101 .x14 (x)
  obtain ⟨h101,l102⟩ := l101.load (j:=102) (ptr:=c.frame) (a:=c.frame+464) (word:=x) e
    (.Regidx 2) (.Regidx 14) 464 .x14 id rfl ok101 (e.readAligned _ _ ok101) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p101_2)) value101 put14 rfl (by decide) rfl
  have r101 : Recorded c (event c.base 101 (some (c.frame+464,8))) m101 m102 := by
    apply h101.recorded
    change event c.base 101 ((m101.regs.get? .x2).map fun a => (a+464#64,8)) = _
    rw [p101_2]; rfl
  have fr102 : Same c p s m102 := Same.advance h.frame c.base 101 .x14 (x)
  have mem : view p m102 = (view p t) := by
    simp only [m102,m101,kept_view,store_view e]
  have saved : Slots c s (view p m102) := by
    simp only [mem]
    exact h.saved
  refine ⟨m102,(r101 (.done _)),⟨⟨l102.stable,fr102,saved⟩,l102.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m102,m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
