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

theorem scoreArgs (e : Boundary c p s)
    (h : At c p s t (c.base+456))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (fit115 : c.a.readWord (c.a.input))
    (val111 : (view p t).read64 (c.a.input) = word c.a.q.peer)
    (val113 : (view p t).read64 (c.frame+464) = x) :
    ∃ u, Segment c.base c.caller t (scoreArgsEvents c) u ∧ At c p s u (c.base+488) ∧
      (view p u) = ((((view p t).write64 (c.frame+96) (word c.a.q.peer)).write64 (c.frame+104) (x)).write64 (c.frame+112) ((1#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+96) := by
  let m114 := t
  have l114 : Live c p s m114 114 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p114_2 : m114.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok114 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value114 : loadWord p m114 (c.frame+24) = c.a.input := by
    rw [readView]
    simp only [m114,kept_view,store_view e]
    exact h.saved.input
  let m115 := advanceRegister c.base 114 m114 .x11 (c.a.input)
  obtain ⟨h114,l115⟩ := l114.load (j:=115) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok114 (e.readAligned _ _ ok114) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p114_2)) value114 put11 rfl (by decide) rfl
  have r114 : Recorded c (event c.base 114 (some (c.frame+24,8))) m114 m115 := by
    apply h114.recorded
    change event c.base 114 ((m114.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p114_2]; rfl
  have p115_11 : m115.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok115 : c.access (c.a.input) 8 := ⟨rfl,(.inr fit115)⟩
  have value115 : loadWord p m115 (c.a.input) = word c.a.q.peer := by
    rw [readView]
    simp only [m115,m114,kept_view,store_view e]
    exact val111
  let m116 := advanceRegister c.base 115 m115 .x14 (word c.a.q.peer)
  obtain ⟨h115,l116⟩ := l115.load (j:=116) (ptr:=c.a.input) (a:=c.a.input) (word:=word c.a.q.peer) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok115 (e.readAligned _ _ ok115) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p115_11)) value115 put14 rfl (by decide) rfl
  have r115 : Recorded c (event c.base 115 (some (c.a.input,8))) m115 m116 := by
    apply h115.recorded
    change event c.base 115 ((m115.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p115_11]; simp
  have p116_2 : m116.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p116_14 : m116.regs.get? .x14 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok116 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m117 := storeAdvanced p c.base 116 m116 (c.frame+96) (word c.a.q.peer)
  obtain ⟨h116,l117⟩ := l116.store (j:=117) (ptr:=c.frame) (a:=c.frame+96) (word:=word c.a.q.peer) e
    (.Regidx 14) (.Regidx 2) 96 rfl ok116 (e.writeAligned _ ok116) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p116_2)) (reg14 _ _ ((prepare_read (by decide)).trans p116_14)) rfl
  have r116 : Recorded c (event c.base 116 (some (c.frame+96,8))) m116 m117 := by
    apply h116.recorded
    change event c.base 116 ((m116.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p116_2]; rfl
  have p117_2 : m117.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok117 : c.access (c.frame+464) 8 := ⟨rfl,(.inl ⟨464,by decide,by decide,by decide,rfl⟩)⟩
  have value117 : loadWord p m117 (c.frame+464) = x := by
    rw [readView]
    simp only [m117,m116,m115,m114,kept_view,store_view e]
    rw [savedWord e _ (c.frame+96) (c.frame+464) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨464,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val113
  let m118 := advanceRegister c.base 117 m117 .x14 (x)
  obtain ⟨h117,l118⟩ := l117.load (j:=118) (ptr:=c.frame) (a:=c.frame+464) (word:=x) e
    (.Regidx 2) (.Regidx 14) 464 .x14 id rfl ok117 (e.readAligned _ _ ok117) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p117_2)) value117 put14 rfl (by decide) rfl
  have r117 : Recorded c (event c.base 117 (some (c.frame+464,8))) m117 m118 := by
    apply h117.recorded
    change event c.base 117 ((m117.regs.get? .x2).map fun a => (a+464#64,8)) = _
    rw [p117_2]; rfl
  have p118_2 : m118.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m118,m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p118_14 : m118.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m118,m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok118 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m119 := storeAdvanced p c.base 118 m118 (c.frame+104) (x)
  obtain ⟨h118,l119⟩ := l118.store (j:=119) (ptr:=c.frame) (a:=c.frame+104) (word:=x) e
    (.Regidx 14) (.Regidx 2) 104 rfl ok118 (e.writeAligned _ ok118) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p118_2)) (reg14 _ _ ((prepare_read (by decide)).trans p118_14)) rfl
  have r118 : Recorded c (event c.base 118 (some (c.frame+104,8))) m118 m119 := by
    apply h118.recorded
    change event c.base 118 ((m118.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p118_2]; rfl
  have ex119 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 119 m119) _ (.Regidx 0) (.Regidx 14) .ADDI (0#64) 1
    rfl (put14 _ _)
  let m120 := advanceRegister c.base 119 m119 .x14 ((1#64))
  obtain ⟨h119,l120⟩ := l119.writeReg (j:=120) e .x14 ((1#64)) rfl (by decide) rfl ex119
  have r119 : Recorded c (event c.base 119) m119 m120 := h119.recorded rfl
  have p120_2 : m120.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p120_14 : m120.regs.get? .x14 = some ((1#64)) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok120 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m121 := storeAdvanced p c.base 120 m120 (c.frame+112) ((1#64))
  obtain ⟨h120,l121⟩ := l120.store (j:=121) (ptr:=c.frame) (a:=c.frame+112) (word:=(1#64)) e
    (.Regidx 14) (.Regidx 2) 112 rfl ok120 (e.writeAligned _ ok120) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p120_2)) (reg14 _ _ ((prepare_read (by decide)).trans p120_14)) rfl
  have r120 : Recorded c (event c.base 120 (some (c.frame+112,8))) m120 m121 := by
    apply h120.recorded
    change event c.base 120 ((m120.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p120_2]; rfl
  have p121_2 : m121.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m121,m120,m119,m118,m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex121 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 121 m121) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 96
    (read_x2 _ _ ((prepare_read (by decide)).trans p121_2)) (put11 _ _)
  let m122 := advanceRegister c.base 121 m121 .x11 (c.frame+96)
  obtain ⟨h121,l122⟩ := l121.writeReg (j:=122) e .x11 (c.frame+96) rfl (by decide) rfl ex121
  have r121 : Recorded c (event c.base 121) m121 m122 := h121.recorded rfl
  have fr115 : Same c p s m115 := Same.advance h.frame c.base 114 .x11 (c.a.input)
  have fr116 : Same c p s m116 := Same.advance fr115 c.base 115 .x14 (word c.a.q.peer)
  have fr117 : Same c p s m117 := store_frame e fr116 ok116
  have fr118 : Same c p s m118 := Same.advance fr117 c.base 117 .x14 (x)
  have fr119 : Same c p s m119 := store_frame e fr118 ok118
  have fr120 : Same c p s m120 := Same.advance fr119 c.base 119 .x14 ((1#64))
  have fr121 : Same c p s m121 := store_frame e fr120 ok120
  have fr122 : Same c p s m122 := Same.advance fr121 c.base 121 .x11 (c.frame+96)
  have mem : view p m122 = ((((view p t).write64 (c.frame+96) (word c.a.q.peer)).write64 (c.frame+104) (x)).write64 (c.frame+112) ((1#64))) := by
    simp only [m122,m121,m120,m119,m118,m117,m116,m115,m114,kept_view,store_view e]
  have saved : Slots c s (view p m122) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word c.a.q.peer)) 104 (by decide) (by decide) (by decide) (x)) 112 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨m122,(r114 (r115 (r116 (r117 (r118 (r119 (r120 (r121 (.done _))))))))),⟨⟨l122.stable,fr122,saved⟩,l122.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m122,m121,m120,m119,m118,m117,m116,m115,m114,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem freeArgs (e : Boundary c p s)
    (h : At c p s t (c.base+548))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (fit137 : c.a.readWord (c.a.state+1424))
    (val121 : (view p t).read64 (c.a.state+1424) = word c.a.q.pending)
    (fit139 : c.a.readWord (c.a.state+1432))
    (val123 : (view p t).read64 (c.a.state+1432) = word c.a.q.heads.length) :
    ∃ u, Segment c.base c.caller t (freeArgsEvents c) u ∧ At c p s u (c.base+564) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((0#64)) ∧
      u.regs.get? .x15 = some ((word c.a.q.pending + c.a.state)) ∧
      u.regs.get? .x16 = some (word c.a.q.heads.length) := by
  let m137 := t
  have l137 : Live c p s m137 137 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p137_10 : m137.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok137 : c.access (c.a.state+1424) 8 := ⟨rfl,(.inr fit137)⟩
  have value137 : loadWord p m137 (c.a.state+1424) = word c.a.q.pending := by
    rw [readView]
    simp only [m137,kept_view,store_view e]
    exact val121
  let m138 := advanceRegister c.base 137 m137 .x15 (word c.a.q.pending)
  obtain ⟨h137,l138⟩ := l137.load (j:=138) (ptr:=c.a.state) (a:=c.a.state+1424) (word:=word c.a.q.pending) e
    (.Regidx 10) (.Regidx 15) 1424 .x15 id rfl ok137 (e.readAligned _ _ ok137) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p137_10)) value137 put15 rfl (by decide) rfl
  have r137 : Recorded c (event c.base 137 (some (c.a.state+1424,8))) m137 m138 := by
    apply h137.recorded
    change event c.base 137 ((m137.regs.get? .x10).map fun a => (a+1424#64,8)) = _
    rw [p137_10]; rfl
  have p138_15 : m138.regs.get? .x15 = some (word c.a.q.pending) := by
    simp (disch := decide) only [m138,m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p138_10 : m138.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m138,m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex138 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 138 m138) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) .ADD (word c.a.q.pending) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p138_15)) (reg10 _ _ ((prepare_read (by decide)).trans p138_10)) (put15 _ _)
  let m139 := advanceRegister c.base 138 m138 .x15 ((word c.a.q.pending + c.a.state))
  obtain ⟨h138,l139⟩ := l138.writeReg (j:=139) e .x15 ((word c.a.q.pending + c.a.state)) rfl (by decide) rfl ex138
  have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
  have p139_10 : m139.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok139 : c.access (c.a.state+1432) 8 := ⟨rfl,(.inr fit139)⟩
  have value139 : loadWord p m139 (c.a.state+1432) = word c.a.q.heads.length := by
    rw [readView]
    simp only [m139,m138,m137,kept_view,store_view e]
    exact val123
  let m140 := advanceRegister c.base 139 m139 .x16 (word c.a.q.heads.length)
  obtain ⟨h139,l140⟩ := l139.load (j:=140) (ptr:=c.a.state) (a:=c.a.state+1432) (word:=word c.a.q.heads.length) e
    (.Regidx 10) (.Regidx 16) 1432 .x16 id rfl ok139 (e.readAligned _ _ ok139) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p139_10)) value139 put16 rfl (by decide) rfl
  have r139 : Recorded c (event c.base 139 (some (c.a.state+1432,8))) m139 m140 := by
    apply h139.recorded
    change event c.base 139 ((m139.regs.get? .x10).map fun a => (a+1432#64,8)) = _
    rw [p139_10]; rfl
  have ex140 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 140 m140) _ (.Regidx 0) (.Regidx 14) .ADDI (0#64) 0
    rfl (put14 _ _)
  have same140 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same140] at ex140
  let m141 := advanceRegister c.base 140 m140 .x14 ((0#64))
  obtain ⟨h140,l141⟩ := l140.writeReg (j:=141) e .x14 ((0#64)) rfl (by decide) rfl ex140
  have r140 : Recorded c (event c.base 140) m140 m141 := h140.recorded rfl
  have fr138 : Same c p s m138 := Same.advance h.frame c.base 137 .x15 (word c.a.q.pending)
  have fr139 : Same c p s m139 := Same.advance fr138 c.base 138 .x15 ((word c.a.q.pending + c.a.state))
  have fr140 : Same c p s m140 := Same.advance fr139 c.base 139 .x16 (word c.a.q.heads.length)
  have fr141 : Same c p s m141 := Same.advance fr140 c.base 140 .x14 ((0#64))
  have mem : view p m141 = (view p t) := by
    simp only [m141,m140,m139,m138,m137,kept_view,store_view e]
  have saved : Slots c s (view p m141) := by
    simp only [mem]
    exact h.saved
  refine ⟨m141,(r137 (r138 (r139 (r140 (.done _))))),⟨⟨l141.stable,fr141,saved⟩,l141.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m141,m140,m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem checkRow (e : Boundary c p s) (ix : Nat)
    (h : At c p s t (c.base+568))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some ((c.a.state+slot c.a.q ix)))
    (in6 : t.regs.get? .x16 = some (y))
    (fit142 : c.a.readWord ((c.a.state+slot c.a.q ix)))
    (val127 : (view p t).read64 ((c.a.state+slot c.a.q ix)) = v) :
    ∃ u, Segment c.base c.caller t (checkRowEvents c ix) u ∧ At c p s u (c.base+580) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = some ((v >>> 32)) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((c.a.state+slot c.a.q ix)) ∧
      u.regs.get? .x16 = some (y) ∧
      u.regs.get? .x17 = some (v) := by
  let m142 := t
  have l142 : Live c p s m142 142 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p142_15 : m142.regs.get? .x15 = some ((c.a.state+slot c.a.q ix)) := by
    simp (disch := decide) only [m142,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok142 : c.access ((c.a.state+slot c.a.q ix)) 8 := ⟨rfl,(.inr fit142)⟩
  have value142 : loadWord p m142 ((c.a.state+slot c.a.q ix)) = v := by
    rw [readView]
    simp only [m142,kept_view,store_view e]
    exact val127
  let m143 := advanceRegister c.base 142 m142 .x17 (v)
  obtain ⟨h142,l143⟩ := l142.load (j:=143) (ptr:=(c.a.state+slot c.a.q ix)) (a:=(c.a.state+slot c.a.q ix)) (word:=v) e
    (.Regidx 15) (.Regidx 17) 0 .x17 id rfl ok142 (e.readAligned _ _ ok142) (by change (c.a.state+slot c.a.q ix) + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p142_15)) value142 put17 rfl (by decide) rfl
  have r142 : Recorded c (event c.base 142 (some ((c.a.state+slot c.a.q ix),8))) m142 m143 := by
    apply h142.recorded
    change event c.base 142 ((m142.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p142_15]; simp
  have p143_17 : m143.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m143,m142,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex143 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 143 m143) _ (.Regidx 17) (.Regidx 13) .ADDI (v) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p143_17)) (put13 _ _)
  have same143 : BehaviourPenalty.RISCV64.immediateResult .ADDI (v) 0 = v := by
    change v + 0#64 = _
    simp
  rw [same143] at ex143
  let m144 := advanceRegister c.base 143 m143 .x13 (v)
  obtain ⟨h143,l144⟩ := l143.writeReg (j:=144) e .x13 (v) rfl (by decide) rfl ex143
  have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
  have p144_13 : m144.regs.get? .x13 = some (v) := by
    simp (disch := decide) only [m144,m143,m142,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex144 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 144 m144) _ (.Regidx 13) (.Regidx 13) .SRLI (v) 32
    (reg13 _ _ ((prepare_read (by decide)).trans p144_13)) (put13 _ _)
  let m145 := advanceRegister c.base 144 m144 .x13 ((v >>> 32))
  obtain ⟨h144,l145⟩ := l144.writeReg (j:=145) e .x13 ((v >>> 32)) rfl (by decide) rfl ex144
  have r144 : Recorded c (event c.base 144) m144 m145 := h144.recorded rfl
  have fr143 : Same c p s m143 := Same.advance h.frame c.base 142 .x17 (v)
  have fr144 : Same c p s m144 := Same.advance fr143 c.base 143 .x13 (v)
  have fr145 : Same c p s m145 := Same.advance fr144 c.base 144 .x13 ((v >>> 32))
  have mem : view p m145 = (view p t) := by
    simp only [m145,m144,m143,m142,kept_view,store_view e]
  have saved : Slots c s (view p m145) := by
    simp only [mem]
    exact h.saved
  refine ⟨m145,(r142 (r143 (r144 (.done _)))),⟨⟨l145.stable,fr145,saved⟩,l145.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m145,m144,m143,m142,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem advanceRow (e : Boundary c p s)
    (h : At c p s t (c.base+584))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v)) :
    ∃ u, Segment c.base c.caller t (advanceRowEvents c) u ∧ At c p s u (c.base+596) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x + 1)) ∧
      u.regs.get? .x15 = some ((y + 96)) ∧
      u.regs.get? .x16 = some ((v - 1)) := by
  let m146 := t
  have l146 : Live c p s m146 146 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p146_15 : m146.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex146 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 146 m146) _ (.Regidx 15) (.Regidx 15) .ADDI (y) 96
    (reg15 _ _ ((prepare_read (by decide)).trans p146_15)) (put15 _ _)
  let m147 := advanceRegister c.base 146 m146 .x15 ((y + 96))
  obtain ⟨h146,l147⟩ := l146.writeReg (j:=147) e .x15 ((y + 96)) rfl (by decide) rfl ex146
  have r146 : Recorded c (event c.base 146) m146 m147 := h146.recorded rfl
  have p147_14 : m147.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m147,m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex147 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 147 m147) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 1
    (reg14 _ _ ((prepare_read (by decide)).trans p147_14)) (put14 _ _)
  let m148 := advanceRegister c.base 147 m147 .x14 ((x + 1))
  obtain ⟨h147,l148⟩ := l147.writeReg (j:=148) e .x14 ((x + 1)) rfl (by decide) rfl ex147
  have r147 : Recorded c (event c.base 147) m147 m148 := h147.recorded rfl
  have p148_16 : m148.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m148,m147,m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex148 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 148 m148) _ (.Regidx 16) (.Regidx 16) .ADDI (v) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p148_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex148
  let m149 := advanceRegister c.base 148 m148 .x16 ((v - 1))
  obtain ⟨h148,l149⟩ := l148.writeReg (j:=149) e .x16 ((v - 1)) rfl (by decide) rfl ex148
  have r148 : Recorded c (event c.base 148) m148 m149 := h148.recorded rfl
  have fr147 : Same c p s m147 := Same.advance h.frame c.base 146 .x15 ((y + 96))
  have fr148 : Same c p s m148 := Same.advance fr147 c.base 147 .x14 ((x + 1))
  have fr149 : Same c p s m149 := Same.advance fr148 c.base 148 .x16 ((v - 1))
  have mem : view p m149 = (view p t) := by
    simp only [m149,m148,m147,m146,kept_view,store_view e]
  have saved : Slots c s (view p m149) := by
    simp only [mem]
    exact h.saved
  refine ⟨m149,(r146 (r147 (r148 (.done _)))),⟨⟨l149.stable,fr149,saved⟩,l149.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m149,m148,m147,m146,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


end Libp2p.RpcMsg.RISCV64
