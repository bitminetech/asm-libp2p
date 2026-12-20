import Models.RpcMsgRISCV64ExtraEvents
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

theorem locateRow (e : Boundary c p s)
    (h : At c p s t (c.base+400))
    (in4 : t.regs.get? .x14 = some (x))
    (fit101 : c.a.readWord (c.a.state+1344))
    (val96 : (view p t).read64 (c.a.state+1344) = word c.a.q.table) :
    ∃ u, Segment c.base c.caller t (locateRowEvents c) u ∧ At c p s u (c.base+424) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (((word c.a.q.table + c.a.state) + (x * (456#64)))) := by
  let m100 := t
  have l100 : Live c p s m100 100 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p100_2 : m100.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok100 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value100 : loadWord p m100 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m100,kept_view,store_view e]
    exact h.saved.state
  let m101 := advanceRegister c.base 100 m100 .x10 (c.a.state)
  obtain ⟨h100,l101⟩ := l100.load (j:=101) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok100 (e.readAligned _ _ ok100) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p100_2)) value100 put10 rfl (by decide) rfl
  have r100 : Recorded c (event c.base 100 (some (c.frame+16,8))) m100 m101 := by
    apply h100.recorded
    change event c.base 100 ((m100.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p100_2]; rfl
  have p101_10 : m101.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok101 : c.access (c.a.state+1344) 8 := ⟨rfl,(.inr fit101)⟩
  have value101 : loadWord p m101 (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    simp only [m101,m100,kept_view,store_view e]
    exact val96
  let m102 := advanceRegister c.base 101 m101 .x16 (word c.a.q.table)
  obtain ⟨h101,l102⟩ := l101.load (j:=102) (ptr:=c.a.state) (a:=c.a.state+1344) (word:=word c.a.q.table) e
    (.Regidx 10) (.Regidx 16) 1344 .x16 id rfl ok101 (e.readAligned _ _ ok101) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p101_10)) value101 put16 rfl (by decide) rfl
  have r101 : Recorded c (event c.base 101 (some (c.a.state+1344,8))) m101 m102 := by
    apply h101.recorded
    change event c.base 101 ((m101.regs.get? .x10).map fun a => (a+1344#64,8)) = _
    rw [p101_10]; rfl
  have p102_16 : m102.regs.get? .x16 = some (word c.a.q.table) := by
    simp (disch := decide) only [m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p102_10 : m102.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex102 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 102 m102) _ (.Regidx 16) (.Regidx 10) (.Regidx 16) .ADD (word c.a.q.table) (c.a.state)
    (reg16 _ _ ((prepare_read (by decide)).trans p102_16)) (reg10 _ _ ((prepare_read (by decide)).trans p102_10)) (put16 _ _)
  let m103 := advanceRegister c.base 102 m102 .x16 ((word c.a.q.table + c.a.state))
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x16 ((word c.a.q.table + c.a.state)) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have ex103 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 103 m103) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 456
    rfl (put17 _ _)
  let m104 := advanceRegister c.base 103 m103 .x17 ((456#64))
  obtain ⟨h103,l104⟩ := l103.writeReg (j:=104) e .x17 ((456#64)) rfl (by decide) rfl ex103
  have r103 : Recorded c (event c.base 103) m103 m104 := h103.recorded rfl
  have p104_14 : m104.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m104,m103,m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p104_17 : m104.regs.get? .x17 = some ((456#64)) := by
    simp (disch := decide) only [m104,m103,m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex104 := ShellSize.RISCV64.execute_multiply (prepared c.base 104 m104) (.Regidx 14) (.Regidx 17) (.Regidx 14) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans p104_14)) (reg17 _ _ ((prepare_read (by decide)).trans p104_17)) (put14 _ _)
  let m105 := advanceRegister c.base 104 m104 .x14 ((x * (456#64)))
  obtain ⟨h104,l105⟩ := l104.writeReg (j:=105) e .x14 ((x * (456#64))) rfl (by decide) rfl ex104
  have r104 : Recorded c (event c.base 104) m104 m105 := h104.recorded rfl
  have p105_16 : m105.regs.get? .x16 = some ((word c.a.q.table + c.a.state)) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p105_14 : m105.regs.get? .x14 = some ((x * (456#64))) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex105 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 105 m105) _ (.Regidx 16) (.Regidx 14) (.Regidx 16) .ADD ((word c.a.q.table + c.a.state)) ((x * (456#64)))
    (reg16 _ _ ((prepare_read (by decide)).trans p105_16)) (reg14 _ _ ((prepare_read (by decide)).trans p105_14)) (put16 _ _)
  let m106 := advanceRegister c.base 105 m105 .x16 (((word c.a.q.table + c.a.state) + (x * (456#64))))
  obtain ⟨h105,l106⟩ := l105.writeReg (j:=106) e .x16 (((word c.a.q.table + c.a.state) + (x * (456#64)))) rfl (by decide) rfl ex105
  have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
  have fr101 : Same c p s m101 := Same.advance h.frame c.base 100 .x10 (c.a.state)
  have fr102 : Same c p s m102 := Same.advance fr101 c.base 101 .x16 (word c.a.q.table)
  have fr103 : Same c p s m103 := Same.advance fr102 c.base 102 .x16 ((word c.a.q.table + c.a.state))
  have fr104 : Same c p s m104 := Same.advance fr103 c.base 103 .x17 ((456#64))
  have fr105 : Same c p s m105 := Same.advance fr104 c.base 104 .x14 ((x * (456#64)))
  have fr106 : Same c p s m106 := Same.advance fr105 c.base 105 .x16 (((word c.a.q.table + c.a.state) + (x * (456#64))))
  have mem : view p m106 = (view p t) := by
    simp only [m106,m105,m104,m103,m102,m101,m100,kept_view,store_view e]
  have saved : Slots c s (view p m106) := by
    simp only [mem]
    exact h.saved
  refine ⟨m106,(r100 (r101 (r102 (r103 (r104 (r105 (.done _))))))),⟨⟨l106.stable,fr106,saved⟩,l106.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m106,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem inspectRow (e : Boundary c p s)
    (h : At c p s t (c.base+424))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (x))
    (fit106 : c.a.readWord (x+8))
    (val101 : (view p t).read64 (x+8) = y) :
    ∃ u, Segment c.base c.caller t (inspectRowEvents c x) u ∧ At c p s u (c.base+432) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x17 = some ((y &&& 1)) := by
  let m106 := t
  have l106 : Live c p s m106 106 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p106_16 : m106.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok106 : c.access (x+8) 8 := ⟨rfl,(.inr fit106)⟩
  have value106 : loadWord p m106 (x+8) = y := by
    rw [readView]
    simp only [m106,kept_view,store_view e]
    exact val101
  let m107 := advanceRegister c.base 106 m106 .x17 (y)
  obtain ⟨h106,l107⟩ := l106.load (j:=107) (ptr:=x) (a:=x+8) (word:=y) e
    (.Regidx 16) (.Regidx 17) 8 .x17 id rfl ok106 (e.readAligned _ _ ok106) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p106_16)) value106 put17 rfl (by decide) rfl
  have r106 : Recorded c (event c.base 106 (some (x+8,8))) m106 m107 := by
    apply h106.recorded
    change event c.base 106 ((m106.regs.get? .x16).map fun a => (a+8#64,8)) = _
    rw [p106_16]; rfl
  have p107_17 : m107.regs.get? .x17 = some (y) := by
    simp (disch := decide) only [m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex107 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 107 m107) _ (.Regidx 17) (.Regidx 17) .ANDI (y) 1
    (reg17 _ _ ((prepare_read (by decide)).trans p107_17)) (put17 _ _)
  let m108 := advanceRegister c.base 107 m107 .x17 ((y &&& 1))
  obtain ⟨h107,l108⟩ := l107.writeReg (j:=108) e .x17 ((y &&& 1)) rfl (by decide) rfl ex107
  have r107 : Recorded c (event c.base 107) m107 m108 := h107.recorded rfl
  have fr107 : Same c p s m107 := Same.advance h.frame c.base 106 .x17 (y)
  have fr108 : Same c p s m108 := Same.advance fr107 c.base 107 .x17 ((y &&& 1))
  have mem : view p m108 = (view p t) := by
    simp only [m108,m107,m106,kept_view,store_view e]
  have saved : Slots c s (view p m108) := by
    simp only [mem]
    exact h.saved
  refine ⟨m108,(r106 (r107 (.done _))),⟨⟨l108.stable,fr108,saved⟩,l108.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m108,m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]


theorem readFlag (e : Boundary c p s)
    (h : At c p s t (c.base+436))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (val104 : (view p t).read64 (c.frame+88) = x) :
    ∃ u, Segment c.base c.caller t (readFlagEvents c) u ∧ At c p s u (c.base+440) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (x) := by
  let m109 := t
  have l109 : Live c p s m109 109 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p109_2 : m109.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok109 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value109 : loadWord p m109 (c.frame+88) = x := by
    rw [readView]
    simp only [m109,kept_view,store_view e]
    exact val104
  let m110 := advanceRegister c.base 109 m109 .x14 (x)
  obtain ⟨h109,l110⟩ := l109.load (j:=110) (ptr:=c.frame) (a:=c.frame+88) (word:=x) e
    (.Regidx 2) (.Regidx 14) 88 .x14 id rfl ok109 (e.readAligned _ _ ok109) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p109_2)) value109 put14 rfl (by decide) rfl
  have r109 : Recorded c (event c.base 109 (some (c.frame+88,8))) m109 m110 := by
    apply h109.recorded
    change event c.base 109 ((m109.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p109_2]; rfl
  have fr110 : Same c p s m110 := Same.advance h.frame c.base 109 .x14 (x)
  have mem : view p m110 = (view p t) := by
    simp only [m110,m109,kept_view,store_view e]
  have saved : Slots c s (view p m110) := by
    simp only [mem]
    exact h.saved
  refine ⟨m110,(r109 (.done _)),⟨⟨l110.stable,fr110,saved⟩,l110.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m110,m109,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem readLimit (e : Boundary c p s)
    (h : At c p s t (c.base+444))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (val106 : (view p t).read64 (c.frame+80) = x)
    (fit112 : c.a.readWord (c.a.state+696))
    (val107 : (view p t).read64 (c.a.state+696) = c.a.q.limit) :
    ∃ u, Segment c.base c.caller t (readLimitEvents c) u ∧ At c p s u (c.base+452) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some (c.a.q.limit) := by
  let m111 := t
  have l111 : Live c p s m111 111 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p111_2 : m111.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok111 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value111 : loadWord p m111 (c.frame+80) = x := by
    rw [readView]
    simp only [m111,kept_view,store_view e]
    exact val106
  let m112 := advanceRegister c.base 111 m111 .x14 (x)
  obtain ⟨h111,l112⟩ := l111.load (j:=112) (ptr:=c.frame) (a:=c.frame+80) (word:=x) e
    (.Regidx 2) (.Regidx 14) 80 .x14 id rfl ok111 (e.readAligned _ _ ok111) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p111_2)) value111 put14 rfl (by decide) rfl
  have r111 : Recorded c (event c.base 111 (some (c.frame+80,8))) m111 m112 := by
    apply h111.recorded
    change event c.base 111 ((m111.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p111_2]; rfl
  have p112_10 : m112.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok112 : c.access (c.a.state+696) 8 := ⟨rfl,(.inr fit112)⟩
  have value112 : loadWord p m112 (c.a.state+696) = c.a.q.limit := by
    rw [readView]
    simp only [m112,m111,kept_view,store_view e]
    exact val107
  let m113 := advanceRegister c.base 112 m112 .x15 (c.a.q.limit)
  obtain ⟨h112,l113⟩ := l112.load (j:=113) (ptr:=c.a.state) (a:=c.a.state+696) (word:=c.a.q.limit) e
    (.Regidx 10) (.Regidx 15) 696 .x15 id rfl ok112 (e.readAligned _ _ ok112) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p112_10)) value112 put15 rfl (by decide) rfl
  have r112 : Recorded c (event c.base 112 (some (c.a.state+696,8))) m112 m113 := by
    apply h112.recorded
    change event c.base 112 ((m112.regs.get? .x10).map fun a => (a+696#64,8)) = _
    rw [p112_10]; rfl
  have fr112 : Same c p s m112 := Same.advance h.frame c.base 111 .x14 (x)
  have fr113 : Same c p s m113 := Same.advance fr112 c.base 112 .x15 (c.a.q.limit)
  have mem : view p m113 = (view p t) := by
    simp only [m113,m112,m111,kept_view,store_view e]
  have saved : Slots c s (view p m113) := by
    simp only [mem]
    exact h.saved
  refine ⟨m113,(r111 (r112 (.done _))),⟨⟨l113.stable,fr113,saved⟩,l113.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


end Libp2p.RpcMsg.RISCV64
