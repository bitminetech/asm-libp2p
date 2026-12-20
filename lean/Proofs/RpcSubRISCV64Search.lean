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

theorem getSubscription (e : Boundary c p s)
    (h : At c p s t (c.base+416))
    (val101 : (view p t).read64 (c.frame+72) = x) :
    ∃ u, Segment c.base c.caller t (getSubscriptionEvents c) u ∧ At c p s u (c.base+420) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some (x) := by
  let m104 := t
  have l104 : Live c p s m104 104 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p104_2 : m104.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m104,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok104 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value104 : loadWord p m104 (c.frame+72) = x := by
    rw [readView]
    simp only [m104,kept_view,store_view e]
    exact val101
  let m105 := advanceRegister c.base 104 m104 .x16 (x)
  obtain ⟨h104,l105⟩ := l104.load (j:=105) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 2) (.Regidx 16) 72 .x16 id rfl ok104 (e.readAligned _ _ ok104) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p104_2)) value104 put16 rfl (by decide) rfl
  have r104 : Recorded c (event c.base 104 (some (c.frame+72,8))) m104 m105 := by
    apply h104.recorded
    change event c.base 104 ((m104.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p104_2]; rfl
  have fr105 : Same c p s m105 := Same.advance h.frame c.base 104 .x16 (x)
  have mem : view p m105 = (view p t) := by
    simp only [m105,m104,kept_view,store_view e]
  have saved : Slots c s (view p m105) := by
    simp only [mem]
    exact h.saved
  refine ⟨m105,(r104 (.done _)),⟨⟨l105.stable,fr105,saved⟩,l105.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m105,m104,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem freeArgs (e : Boundary c p s)
    (h : At c p s t (c.base+424))
    (fit107 : c.a.readWord (c.a.state+1344))
    (val104 : (view p t).read64 (c.a.state+1344) = word c.a.q.table)
    (fit109 : c.a.readWord (c.a.state+1352))
    (val106 : (view p t).read64 (c.a.state+1352) = word c.a.q.entries.length) :
    ∃ u, Segment c.base c.caller t (freeArgsEvents c) u ∧ At c p s u (c.base+444) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((0#64)) ∧
      u.regs.get? .x15 = some ((word c.a.q.table + c.a.state)) ∧
      u.regs.get? .x16 = some (word c.a.q.entries.length) := by
  let m106 := t
  have l106 : Live c p s m106 106 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p106_2 : m106.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok106 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value106 : loadWord p m106 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m106,kept_view,store_view e]
    exact h.saved.state
  let m107 := advanceRegister c.base 106 m106 .x10 (c.a.state)
  obtain ⟨h106,l107⟩ := l106.load (j:=107) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok106 (e.readAligned _ _ ok106) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p106_2)) value106 put10 rfl (by decide) rfl
  have r106 : Recorded c (event c.base 106 (some (c.frame+16,8))) m106 m107 := by
    apply h106.recorded
    change event c.base 106 ((m106.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p106_2]; rfl
  have p107_10 : m107.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok107 : c.access (c.a.state+1344) 8 := ⟨rfl,(.inr fit107)⟩
  have value107 : loadWord p m107 (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    simp only [m107,m106,kept_view,store_view e]
    exact val104
  let m108 := advanceRegister c.base 107 m107 .x15 (word c.a.q.table)
  obtain ⟨h107,l108⟩ := l107.load (j:=108) (ptr:=c.a.state) (a:=c.a.state+1344) (word:=word c.a.q.table) e
    (.Regidx 10) (.Regidx 15) 1344 .x15 id rfl ok107 (e.readAligned _ _ ok107) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p107_10)) value107 put15 rfl (by decide) rfl
  have r107 : Recorded c (event c.base 107 (some (c.a.state+1344,8))) m107 m108 := by
    apply h107.recorded
    change event c.base 107 ((m107.regs.get? .x10).map fun a => (a+1344#64,8)) = _
    rw [p107_10]; rfl
  have p108_15 : m108.regs.get? .x15 = some (word c.a.q.table) := by
    simp (disch := decide) only [m108,m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p108_10 : m108.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m108,m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex108 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 108 m108) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) .ADD (word c.a.q.table) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p108_15)) (reg10 _ _ ((prepare_read (by decide)).trans p108_10)) (put15 _ _)
  let m109 := advanceRegister c.base 108 m108 .x15 ((word c.a.q.table + c.a.state))
  obtain ⟨h108,l109⟩ := l108.writeReg (j:=109) e .x15 ((word c.a.q.table + c.a.state)) rfl (by decide) rfl ex108
  have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl
  have p109_10 : m109.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m109,m108,m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok109 : c.access (c.a.state+1352) 8 := ⟨rfl,(.inr fit109)⟩
  have value109 : loadWord p m109 (c.a.state+1352) = word c.a.q.entries.length := by
    rw [readView]
    simp only [m109,m108,m107,m106,kept_view,store_view e]
    exact val106
  let m110 := advanceRegister c.base 109 m109 .x16 (word c.a.q.entries.length)
  obtain ⟨h109,l110⟩ := l109.load (j:=110) (ptr:=c.a.state) (a:=c.a.state+1352) (word:=word c.a.q.entries.length) e
    (.Regidx 10) (.Regidx 16) 1352 .x16 id rfl ok109 (e.readAligned _ _ ok109) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p109_10)) value109 put16 rfl (by decide) rfl
  have r109 : Recorded c (event c.base 109 (some (c.a.state+1352,8))) m109 m110 := by
    apply h109.recorded
    change event c.base 109 ((m109.regs.get? .x10).map fun a => (a+1352#64,8)) = _
    rw [p109_10]; rfl
  have ex110 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 110 m110) _ (.Regidx 0) (.Regidx 14) .ADDI (0#64) 0
    rfl (put14 _ _)
  have same110 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same110] at ex110
  let m111 := advanceRegister c.base 110 m110 .x14 ((0#64))
  obtain ⟨h110,l111⟩ := l110.writeReg (j:=111) e .x14 ((0#64)) rfl (by decide) rfl ex110
  have r110 : Recorded c (event c.base 110) m110 m111 := h110.recorded rfl
  have fr107 : Same c p s m107 := Same.advance h.frame c.base 106 .x10 (c.a.state)
  have fr108 : Same c p s m108 := Same.advance fr107 c.base 107 .x15 (word c.a.q.table)
  have fr109 : Same c p s m109 := Same.advance fr108 c.base 108 .x15 ((word c.a.q.table + c.a.state))
  have fr110 : Same c p s m110 := Same.advance fr109 c.base 109 .x16 (word c.a.q.entries.length)
  have fr111 : Same c p s m111 := Same.advance fr110 c.base 110 .x14 ((0#64))
  have mem : view p m111 = (view p t) := by
    simp only [m111,m110,m109,m108,m107,m106,kept_view,store_view e]
  have saved : Slots c s (view p m111) := by
    simp only [mem]
    exact h.saved
  refine ⟨m111,(r106 (r107 (r108 (r109 (r110 (.done _)))))),⟨⟨l111.stable,fr111,saved⟩,l111.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m111,m110,m109,m108,m107,m106,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem checkRow (e : Boundary c p s) (ix : Nat)
    (h : At c p s t (c.base+448))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some ((c.a.topic ix)))
    (in6 : t.regs.get? .x16 = some (y))
    (fit112 : c.a.readWord ((c.a.topic ix)))
    (val110 : (view p t).read64 ((c.a.topic ix)) = v) :
    ∃ u, Segment c.base c.caller t (checkRowEvents c ix) u ∧ At c p s u (c.base+452) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((c.a.topic ix)) ∧
      u.regs.get? .x16 = some (y) ∧
      u.regs.get? .x17 = some (v) := by
  let m112 := t
  have l112 : Live c p s m112 112 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p112_15 : m112.regs.get? .x15 = some ((c.a.topic ix)) := by
    simp (disch := decide) only [m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok112 : c.access ((c.a.topic ix)) 8 := ⟨rfl,(.inr fit112)⟩
  have value112 : loadWord p m112 ((c.a.topic ix)) = v := by
    rw [readView]
    simp only [m112,kept_view,store_view e]
    exact val110
  let m113 := advanceRegister c.base 112 m112 .x17 (v)
  obtain ⟨h112,l113⟩ := l112.load (j:=113) (ptr:=(c.a.topic ix)) (a:=(c.a.topic ix)) (word:=v) e
    (.Regidx 15) (.Regidx 17) 0 .x17 id rfl ok112 (e.readAligned _ _ ok112) (by change (c.a.topic ix) + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p112_15)) value112 put17 rfl (by decide) rfl
  have r112 : Recorded c (event c.base 112 (some ((c.a.topic ix),8))) m112 m113 := by
    apply h112.recorded
    change event c.base 112 ((m112.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p112_15]; simp
  have fr113 : Same c p s m113 := Same.advance h.frame c.base 112 .x17 (v)
  have mem : view p m113 = (view p t) := by
    simp only [m113,m112,kept_view,store_view e]
  have saved : Slots c s (view p m113) := by
    simp only [mem]
    exact h.saved
  refine ⟨m113,(r112 (.done _)),⟨⟨l113.stable,fr113,saved⟩,l113.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem advanceRow (e : Boundary c p s)
    (h : At c p s t (c.base+456))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (advanceRowEvents c) u ∧ At c p s u (c.base+468) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 456)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m114 := t
  have l114 : Live c p s m114 114 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p114_15 : m114.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex114 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 114 m114) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 456
    (reg15 _ _ ((prepare_read (by decide)).trans p114_15)) (put15 _ _)
  let m115 := advanceRegister c.base 114 m114 .x15 ((y + 456))
  obtain ⟨h114,l115⟩ := l114.writeReg (j:=115) e .x15 ((y + 456)) rfl (by decide) rfl ex114
  have r114 : Recorded c (event c.base 114) m114 m115 := h114.recorded rfl
  have p115_14 : m115.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex115 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 115 m115) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p115_14)) (put14 _ _)
  let m116 := advanceRegister c.base 115 m115 .x14 ((x + 1))
  obtain ⟨h115,l116⟩ := l115.writeReg (j:=116) e .x14 ((x + 1)) rfl (by decide) rfl ex115
  have r115 : Recorded c (event c.base 115) m115 m116 := h115.recorded rfl
  have p116_16 : m116.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex116 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 116 m116) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p116_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex116
  let m117 := advanceRegister c.base 116 m116 .x16 ((v - 1))
  obtain ⟨h116,l117⟩ := l116.writeReg (j:=117) e .x16 ((v - 1)) rfl (by decide) rfl ex116
  have r116 : Recorded c (event c.base 116) m116 m117 := h116.recorded rfl
  have fr115 : Same c p s m115 := Same.advance h.frame c.base 114 .x15 ((y + 456))
  have fr116 : Same c p s m116 := Same.advance fr115 c.base 115 .x14 ((x + 1))
  have fr117 : Same c p s m117 := Same.advance fr116 c.base 116 .x16 ((v - 1))
  have mem : view p m117 = (view p t) := by
    simp only [m117,m116,m115,m114,kept_view,store_view e]
  have saved : Slots c s (view p m117) := by
    simp only [mem]
    exact h.saved
  refine ⟨m117,(r114 (r115 (r116 (.done _)))),⟨⟨l117.stable,fr117,saved⟩,l117.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


end Libp2p.RpcSub.RISCV64
