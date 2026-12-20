import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem getGroup (e : Boundary c p s)
    (h : At c p s t (c.base+336))
    (val81 : (view p t).read64 (c.frame+72) = x) :
    ∃ u, Segment c.base c.caller t (getGroupEvents c) u ∧ At c p s u (c.base+340) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = some (x) := by
  let m84 := t
  have l84 : Live c p s m84 84 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p84_2 : m84.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m84,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok84 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value84 : loadWord p m84 (c.frame+72) = x := by
    rw [readView]
    simp only [m84,kept_view,store_view e]
    exact val81
  let m85 := advanceRegister c.base 84 m84 .x15 (x)
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 2) (.Regidx 15) 72 .x15 id rfl ok84 (e.readAligned _ _ ok84) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p84_2)) value84 put15 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.frame+72,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p84_2]; rfl
  have fr85 : Same c p s m85 := Same.advance h.frame c.base 84 .x15 (x)
  have mem : view p m85 = (view p t) := by
    simp only [m85,m84,kept_view,store_view e]
  have saved : Slots c s (view p m85) := by
    simp only [mem]
    exact h.saved
  refine ⟨m85,(r84 (.done _)),⟨⟨l85.stable,fr85,saved⟩,l85.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem getSize (e : Boundary c p s)
    (h : At c p s t (c.base+344))
    (val83 : (view p t).read64 (c.frame+128) = x) :
    ∃ u, Segment c.base c.caller t (getSizeEvents c) u ∧ At c p s u (c.base+348) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some (x) := by
  let m86 := t
  have l86 : Live c p s m86 86 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p86_2 : m86.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok86 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value86 : loadWord p m86 (c.frame+128) = x := by
    rw [readView]
    simp only [m86,kept_view,store_view e]
    exact val83
  let m87 := advanceRegister c.base 86 m86 .x16 (x)
  obtain ⟨h86,l87⟩ := l86.load (j:=87) (ptr:=c.frame) (a:=c.frame+128) (word:=x) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok86 (e.readAligned _ _ ok86) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p86_2)) value86 put16 rfl (by decide) rfl
  have r86 : Recorded c (event c.base 86 (some (c.frame+128,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p86_2]; rfl
  have fr87 : Same c p s m87 := Same.advance h.frame c.base 86 .x16 (x)
  have mem : view p m87 = (view p t) := by
    simp only [m87,m86,kept_view,store_view e]
  have saved : Slots c s (view p m87) := by
    simp only [mem]
    exact h.saved
  refine ⟨m87,(r86 (.done _)),⟨⟨l87.stable,fr87,saved⟩,l87.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m87,m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem startTopic (e : Boundary c p s)
    (h : At c p s t (c.base+360))
    (in6 : t.regs.get? .x16 = some (x))
    (val87 : (view p t).read64 (c.frame+120) = y) :
    ∃ u, Segment c.base c.caller t (startTopicEvents c) u ∧ At c p s u (c.base+380) ∧
      (view p u) = ((view p t).write64 (c.frame+192) (x)) ∧
      u.regs.get? .x14 = some ((c.a.state + y)) ∧
      u.regs.get? .x15 = some (c.frame+208) ∧
      u.regs.get? .x16 = some (x) := by
  let m90 := t
  have l90 : Live c p s m90 90 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p90_2 : m90.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok90 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value90 : loadWord p m90 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m90,kept_view,store_view e]
    exact h.saved.state
  let m91 := advanceRegister c.base 90 m90 .x14 (c.a.state)
  obtain ⟨h90,l91⟩ := l90.load (j:=91) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 14) 16 .x14 id rfl ok90 (e.readAligned _ _ ok90) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p90_2)) value90 put14 rfl (by decide) rfl
  have r90 : Recorded c (event c.base 90 (some (c.frame+16,8))) m90 m91 := by
    apply h90.recorded
    change event c.base 90 ((m90.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p90_2]; rfl
  have p91_2 : m91.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok91 : c.access (c.frame+120) 8 := ⟨rfl,(.inl ⟨120,by decide,by decide,by decide,rfl⟩)⟩
  have value91 : loadWord p m91 (c.frame+120) = y := by
    rw [readView]
    simp only [m91,m90,kept_view,store_view e]
    exact val87
  let m92 := advanceRegister c.base 91 m91 .x15 (y)
  obtain ⟨h91,l92⟩ := l91.load (j:=92) (ptr:=c.frame) (a:=c.frame+120) (word:=y) e
    (.Regidx 2) (.Regidx 15) 120 .x15 id rfl ok91 (e.readAligned _ _ ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p91_2)) value91 put15 rfl (by decide) rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+120,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p91_2]; rfl
  have p92_14 : m92.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m92,m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have p92_15 : m92.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m92,m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ex92 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 92 m92) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .ADD (c.a.state) (y)
    (reg14 _ _ ((prepare_read (by decide)).trans p92_14)) (reg15 _ _ ((prepare_read (by decide)).trans p92_15)) (put14 _ _)
  let m93 := advanceRegister c.base 92 m92 .x14 ((c.a.state + y))
  obtain ⟨h92,l93⟩ := l92.writeReg (j:=93) e .x14 ((c.a.state + y)) rfl (by decide) rfl ex92
  have r92 : Recorded c (event c.base 92) m92 m93 := h92.recorded rfl
  have p93_2 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,m92,m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ex93 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 93 m93) _ (.Regidx 2) (.Regidx 15) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p93_2)) (put15 _ _)
  let m94 := advanceRegister c.base 93 m93 .x15 (c.frame+208)
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x15 (c.frame+208) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have p94_2 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have p94_16 : m94.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok94 : c.writable (c.frame+192) := (.inl ⟨192,by decide,by decide,by decide,rfl⟩)
  let m95 := storeAdvanced p c.base 94 m94 (c.frame+192) (x)
  obtain ⟨h94,l95⟩ := l94.store (j:=95) (ptr:=c.frame) (a:=c.frame+192) (word:=x) e
    (.Regidx 16) (.Regidx 2) 192 rfl ok94 (e.writeAligned _ ok94) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p94_2)) (reg16 _ _ ((prepare_read (by decide)).trans p94_16)) rfl
  have r94 : Recorded c (event c.base 94 (some (c.frame+192,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x2).map fun a => (a+192#64,8)) = _
    rw [p94_2]; rfl
  have fr91 : Same c p s m91 := Same.advance h.frame c.base 90 .x14 (c.a.state)
  have fr92 : Same c p s m92 := Same.advance fr91 c.base 91 .x15 (y)
  have fr93 : Same c p s m93 := Same.advance fr92 c.base 92 .x14 ((c.a.state + y))
  have fr94 : Same c p s m94 := Same.advance fr93 c.base 93 .x15 (c.frame+208)
  have fr95 : Same c p s m95 := store_frame e fr94 ok94
  have mem : view p m95 = ((view p t).write64 (c.frame+192) (x)) := by
    simp only [m95,m94,m93,m92,m91,m90,kept_view,store_view e]
  have saved : Slots c s (view p m95) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 192 (by decide) (by decide) (by decide) (x))
  refine ⟨m95,(r90 (r91 (r92 (r93 (r94 (.done _)))))),⟨⟨l95.stable,fr95,saved⟩,l95.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m95,m94,m93,m92,m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem hashArgs (e : Boundary c p s)
    (h : At c p s t (c.base+404)) :
    ∃ u, Segment c.base c.caller t (hashArgsEvents c) u ∧ At c p s u (c.base+416) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.frame+208) ∧
      u.regs.get? .x11 = some (c.frame+192) ∧
      u.regs.get? .x12 = some (c.frame+200) := by
  let m101 := t
  have l101 : Live c p s m101 101 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p101_2 : m101.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex101 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 101 m101) _ (.Regidx 2) (.Regidx 10) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p101_2)) (put10 _ _)
  let m102 := advanceRegister c.base 101 m101 .x10 (c.frame+208)
  obtain ⟨h101,l102⟩ := l101.writeReg (j:=102) e .x10 (c.frame+208) rfl (by decide) rfl ex101
  have r101 : Recorded c (event c.base 101) m101 m102 := h101.recorded rfl
  have p102_2 : m102.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m102,m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex102 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 102 m102) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 192
    (read_x2 _ _ ((prepare_read (by decide)).trans p102_2)) (put11 _ _)
  let m103 := advanceRegister c.base 102 m102 .x11 (c.frame+192)
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x11 (c.frame+192) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have p103_2 : m103.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m103,m102,m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex103 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 103 m103) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 200
    (read_x2 _ _ ((prepare_read (by decide)).trans p103_2)) (put12 _ _)
  let m104 := advanceRegister c.base 103 m103 .x12 (c.frame+200)
  obtain ⟨h103,l104⟩ := l103.writeReg (j:=104) e .x12 (c.frame+200) rfl (by decide) rfl ex103
  have r103 : Recorded c (event c.base 103) m103 m104 := h103.recorded rfl
  have fr102 : Same c p s m102 := Same.advance h.frame c.base 101 .x10 (c.frame+208)
  have fr103 : Same c p s m103 := Same.advance fr102 c.base 102 .x11 (c.frame+192)
  have fr104 : Same c p s m104 := Same.advance fr103 c.base 103 .x12 (c.frame+200)
  have mem : view p m104 = (view p t) := by
    simp only [m104,m103,m102,m101,kept_view,store_view e]
  have saved : Slots c s (view p m104) := by
    simp only [mem]
    exact h.saved
  refine ⟨m104,(r101 (r102 (r103 (.done _)))),⟨⟨l104.stable,fr104,saved⟩,l104.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m104,m103,m102,m101,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem findArgs (e : Boundary c p s)
    (h : At c p s t (c.base+420)) :
    ∃ u, Segment c.base c.caller t (findArgsEvents c) u ∧ At c p s u (c.base+432) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+192) ∧
      u.regs.get? .x12 = some (c.frame+464) := by
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p105_2 : m105.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok105 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value105 : loadWord p m105 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m105,kept_view,store_view e]
    exact h.saved.state
  let m106 := advanceRegister c.base 105 m105 .x10 (c.a.state)
  obtain ⟨h105,l106⟩ := l105.load (j:=106) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok105 (e.readAligned _ _ ok105) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p105_2)) value105 put10 rfl (by decide) rfl
  have r105 : Recorded c (event c.base 105 (some (c.frame+16,8))) m105 m106 := by
    apply h105.recorded
    change event c.base 105 ((m105.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p105_2]; rfl
  have p106_2 : m106.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex106 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 106 m106) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 192
    (read_x2 _ _ ((prepare_read (by decide)).trans p106_2)) (put11 _ _)
  let m107 := advanceRegister c.base 106 m106 .x11 (c.frame+192)
  obtain ⟨h106,l107⟩ := l106.writeReg (j:=107) e .x11 (c.frame+192) rfl (by decide) rfl ex106
  have r106 : Recorded c (event c.base 106) m106 m107 := h106.recorded rfl
  have p107_2 : m107.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex107 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 107 m107) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 464
    (read_x2 _ _ ((prepare_read (by decide)).trans p107_2)) (put12 _ _)
  let m108 := advanceRegister c.base 107 m107 .x12 (c.frame+464)
  obtain ⟨h107,l108⟩ := l107.writeReg (j:=108) e .x12 (c.frame+464) rfl (by decide) rfl ex107
  have r107 : Recorded c (event c.base 107) m107 m108 := h107.recorded rfl
  have fr106 : Same c p s m106 := Same.advance h.frame c.base 105 .x10 (c.a.state)
  have fr107 : Same c p s m107 := Same.advance fr106 c.base 106 .x11 (c.frame+192)
  have fr108 : Same c p s m108 := Same.advance fr107 c.base 107 .x12 (c.frame+464)
  have mem : view p m108 = (view p t) := by
    simp only [m108,m107,m106,m105,kept_view,store_view e]
  have saved : Slots c s (view p m108) := by
    simp only [mem]
    exact h.saved
  refine ⟨m108,(r105 (r106 (r107 (.done _)))),⟨⟨l108.stable,fr108,saved⟩,l108.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m108,m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem getIndex (e : Boundary c p s)
    (h : At c p s t (c.base+436))
    (val106 : (view p t).read64 (c.frame+464) = x) :
    ∃ u, Segment c.base c.caller t (getIndexEvents c) u ∧ At c p s u (c.base+440) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m109 := t
  have l109 : Live c p s m109 109 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p109_2 : m109.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok109 : c.access (c.frame+464) 8 := ⟨rfl,(.inl ⟨464,by decide,by decide,by decide,rfl⟩)⟩
  have value109 : loadWord p m109 (c.frame+464) = x := by
    rw [readView]
    simp only [m109,kept_view,store_view e]
    exact val106
  let m110 := advanceRegister c.base 109 m109 .x14 (x)
  obtain ⟨h109,l110⟩ := l109.load (j:=110) (ptr:=c.frame) (a:=c.frame+464) (word:=x) e
    (.Regidx 2) (.Regidx 14) 464 .x14 id rfl ok109 (e.readAligned _ _ ok109) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p109_2)) value109 put14 rfl (by decide) rfl
  have r109 : Recorded c (event c.base 109 (some (c.frame+464,8))) m109 m110 := by
    apply h109.recorded
    change event c.base 109 ((m109.regs.get? .x2).map fun a => (a+464#64,8)) = _
    rw [p109_2]; rfl
  have fr110 : Same c p s m110 := Same.advance h.frame c.base 109 .x14 (x)
  have mem : view p m110 = (view p t) := by
    simp only [m110,m109,kept_view,store_view e]
  have saved : Slots c s (view p m110) := by
    simp only [mem]
    exact h.saved
  refine ⟨m110,(r109 (.done _)),⟨⟨l110.stable,fr110,saved⟩,l110.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m110,m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcPartial.RISCV64
