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

theorem allocArgs (e : Boundary c p s)
    (h : At c p s t (c.base+668))
    (in1 : t.regs.get? .x11 = some (c.a.actions))
    (in5 : t.regs.get? .x15 = some (x))
    (in6 : t.regs.get? .x16 = some (y))
    (in7 : t.regs.get? .x17 = some (v)) :
    ∃ u, Segment c.base c.caller t (allocArgsEvents c) u ∧ At c p s u (c.base+700) ∧
      (view p u) = ((((view p t).write64 (c.frame+480) ((x + c.a.actions))).write64 (c.frame+488) (v)).write64 (c.frame+496) ((y + v))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+80) ∧
      u.regs.get? .x12 = some (c.frame+472) := by
  let m167 := t
  have l167 : Live c p s m167 167 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p167_15 : m167.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have p167_11 : m167.regs.get? .x11 = some (c.a.actions) := by
    simp (disch := decide) only [m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ex167 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 167 m167) _ (.Regidx 15) (.Regidx 11) (.Regidx 15) .ADD (x) (c.a.actions)
    (reg15 _ _ ((prepare_read (by decide)).trans p167_15)) (reg11 _ _ ((prepare_read (by decide)).trans p167_11)) (put15 _ _)
  let m168 := advanceRegister c.base 167 m167 .x15 ((x + c.a.actions))
  obtain ⟨h167,l168⟩ := l167.writeReg (j:=168) e .x15 ((x + c.a.actions)) rfl (by decide) rfl ex167
  have r167 : Recorded c (event c.base 167) m167 m168 := h167.recorded rfl
  have p168_2 : m168.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have p168_15 : m168.regs.get? .x15 = some ((x + c.a.actions)) := by
    simp (disch := decide) only [m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ok168 : c.writable (c.frame+480) := (.inl ⟨480,by decide,by decide,by decide,rfl⟩)
  let m169 := storeAdvanced p c.base 168 m168 (c.frame+480) ((x + c.a.actions))
  obtain ⟨h168,l169⟩ := l168.store (j:=169) (ptr:=c.frame) (a:=c.frame+480) (word:=(x + c.a.actions)) e
    (.Regidx 15) (.Regidx 2) 480 rfl ok168 (e.writeAligned _ ok168) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p168_2)) (reg15 _ _ ((prepare_read (by decide)).trans p168_15)) rfl
  have r168 : Recorded c (event c.base 168 (some (c.frame+480,8))) m168 m169 := by
    apply h168.recorded
    change event c.base 168 ((m168.regs.get? .x2).map fun a => (a+480#64,8)) = _
    rw [p168_2]; rfl
  have p169_2 : m169.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have p169_17 : m169.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ok169 : c.writable (c.frame+488) := (.inl ⟨488,by decide,by decide,by decide,rfl⟩)
  let m170 := storeAdvanced p c.base 169 m169 (c.frame+488) (v)
  obtain ⟨h169,l170⟩ := l169.store (j:=170) (ptr:=c.frame) (a:=c.frame+488) (word:=v) e
    (.Regidx 17) (.Regidx 2) 488 rfl ok169 (e.writeAligned _ ok169) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p169_2)) (reg17 _ _ ((prepare_read (by decide)).trans p169_17)) rfl
  have r169 : Recorded c (event c.base 169 (some (c.frame+488,8))) m169 m170 := by
    apply h169.recorded
    change event c.base 169 ((m169.regs.get? .x2).map fun a => (a+488#64,8)) = _
    rw [p169_2]; rfl
  have p170_16 : m170.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have p170_17 : m170.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ex170 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 170 m170) _ (.Regidx 16) (.Regidx 17) (.Regidx 16) .ADD (y) (v)
    (reg16 _ _ ((prepare_read (by decide)).trans p170_16)) (reg17 _ _ ((prepare_read (by decide)).trans p170_17)) (put16 _ _)
  let m171 := advanceRegister c.base 170 m170 .x16 ((y + v))
  obtain ⟨h170,l171⟩ := l170.writeReg (j:=171) e .x16 ((y + v)) rfl (by decide) rfl ex170
  have r170 : Recorded c (event c.base 170) m170 m171 := h170.recorded rfl
  have p171_2 : m171.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m171,m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have p171_16 : m171.regs.get? .x16 = some ((y + v)) := by
    simp (disch := decide) only [m171,m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ok171 : c.writable (c.frame+496) := (.inl ⟨496,by decide,by decide,by decide,rfl⟩)
  let m172 := storeAdvanced p c.base 171 m171 (c.frame+496) ((y + v))
  obtain ⟨h171,l172⟩ := l171.store (j:=172) (ptr:=c.frame) (a:=c.frame+496) (word:=(y + v)) e
    (.Regidx 16) (.Regidx 2) 496 rfl ok171 (e.writeAligned _ ok171) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p171_2)) (reg16 _ _ ((prepare_read (by decide)).trans p171_16)) rfl
  have r171 : Recorded c (event c.base 171 (some (c.frame+496,8))) m171 m172 := by
    apply h171.recorded
    change event c.base 171 ((m171.regs.get? .x2).map fun a => (a+496#64,8)) = _
    rw [p171_2]; rfl
  have p172_2 : m172.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m172,m171,m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ok172 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value172 : loadWord p m172 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m172,m171,m170,m169,m168,m167,kept_view,store_view e]
    rw [savedWord e _ (c.frame+496) (c.frame+16) _ ⟨496,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+488) (c.frame+16) _ ⟨488,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+480) (c.frame+16) _ ⟨480,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.state
  let m173 := advanceRegister c.base 172 m172 .x10 (c.a.state)
  obtain ⟨h172,l173⟩ := l172.load (j:=173) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok172 (e.readAligned _ _ ok172) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p172_2)) value172 put10 rfl (by decide) rfl
  have r172 : Recorded c (event c.base 172 (some (c.frame+16,8))) m172 m173 := by
    apply h172.recorded
    change event c.base 172 ((m172.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p172_2]; rfl
  have p173_2 : m173.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m173,m172,m171,m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ex173 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 173 m173) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 80
    (read_x2 _ _ ((prepare_read (by decide)).trans p173_2)) (put11 _ _)
  let m174 := advanceRegister c.base 173 m173 .x11 (c.frame+80)
  obtain ⟨h173,l174⟩ := l173.writeReg (j:=174) e .x11 (c.frame+80) rfl (by decide) rfl ex173
  have r173 : Recorded c (event c.base 173) m173 m174 := h173.recorded rfl
  have p174_2 : m174.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m174,m173,m172,m171,m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]
  have ex174 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 174 m174) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 472
    (read_x2 _ _ ((prepare_read (by decide)).trans p174_2)) (put12 _ _)
  let m175 := advanceRegister c.base 174 m174 .x12 (c.frame+472)
  obtain ⟨h174,l175⟩ := l174.writeReg (j:=175) e .x12 (c.frame+472) rfl (by decide) rfl ex174
  have r174 : Recorded c (event c.base 174) m174 m175 := h174.recorded rfl
  have fr168 : Same c p s m168 := Same.advance h.frame c.base 167 .x15 ((x + c.a.actions))
  have fr169 : Same c p s m169 := store_frame e fr168 ok168
  have fr170 : Same c p s m170 := store_frame e fr169 ok169
  have fr171 : Same c p s m171 := Same.advance fr170 c.base 170 .x16 ((y + v))
  have fr172 : Same c p s m172 := store_frame e fr171 ok171
  have fr173 : Same c p s m173 := Same.advance fr172 c.base 172 .x10 (c.a.state)
  have fr174 : Same c p s m174 := Same.advance fr173 c.base 173 .x11 (c.frame+80)
  have fr175 : Same c p s m175 := Same.advance fr174 c.base 174 .x12 (c.frame+472)
  have mem : view p m175 = ((((view p t).write64 (c.frame+480) ((x + c.a.actions))).write64 (c.frame+488) (v)).write64 (c.frame+496) ((y + v))) := by
    simp only [m175,m174,m173,m172,m171,m170,m169,m168,m167,kept_view,store_view e]
  have saved : Slots c s (view p m175) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 480 (by decide) (by decide) (by decide) ((x + c.a.actions))) 488 (by decide) (by decide) (by decide) (v)) 496 (by decide) (by decide) (by decide) ((y + v)))
  refine ⟨m175,(r167 (r168 (r169 (r170 (r171 (r172 (r173 (r174 (.done _))))))))),⟨⟨l175.stable,fr175,saved⟩,l175.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m175,m174,m173,m172,m171,m170,m169,m168,m167,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6,in7]


theorem readOff (e : Boundary c p s)
    (h : At c p s t (c.base+704))
    (val163 : (view p t).read64 (c.frame+472) = x) :
    ∃ u, Segment c.base c.caller t (readOffEvents c) u ∧ At c p s u (c.base+708) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = some (x) := by
  let m176 := t
  have l176 : Live c p s m176 176 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p176_2 : m176.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m176,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok176 : c.access (c.frame+472) 8 := ⟨rfl,(.inl ⟨472,by decide,by decide,by decide,rfl⟩)⟩
  have value176 : loadWord p m176 (c.frame+472) = x := by
    rw [readView]
    simp only [m176,kept_view,store_view e]
    exact val163
  let m177 := advanceRegister c.base 176 m176 .x15 (x)
  obtain ⟨h176,l177⟩ := l176.load (j:=177) (ptr:=c.frame) (a:=c.frame+472) (word:=x) e
    (.Regidx 2) (.Regidx 15) 472 .x15 id rfl ok176 (e.readAligned _ _ ok176) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p176_2)) value176 put15 rfl (by decide) rfl
  have r176 : Recorded c (event c.base 176 (some (c.frame+472,8))) m176 m177 := by
    apply h176.recorded
    change event c.base 176 ((m176.regs.get? .x2).map fun a => (a+472#64,8)) = _
    rw [p176_2]; rfl
  have fr177 : Same c p s m177 := Same.advance h.frame c.base 176 .x15 (x)
  have mem : view p m177 = (view p t) := by
    simp only [m177,m176,kept_view,store_view e]
  have saved : Slots c s (view p m177) := by
    simp only [mem]
    exact h.saved
  refine ⟨m177,(r176 (.done _)),⟨⟨l177.stable,fr177,saved⟩,l177.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m177,m176,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem dataDest (e : Boundary c p s)
    (h : At c p s t (c.base+712))
    (in5 : t.regs.get? .x15 = some (x))
    (val167 : (view p t).read64 (c.frame+80) = y) :
    ∃ u, Segment c.base c.caller t (dataDestEvents c) u ∧ At c p s u (c.base+724) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.a.state) ∧
      u.regs.get? .x15 = some ((x + c.a.state)) ∧
      u.regs.get? .x16 = some (y) := by
  let m178 := t
  have l178 : Live c p s m178 178 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p178_2 : m178.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok178 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value178 : loadWord p m178 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m178,kept_view,store_view e]
    exact h.saved.state
  let m179 := advanceRegister c.base 178 m178 .x14 (c.a.state)
  obtain ⟨h178,l179⟩ := l178.load (j:=179) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 14) 16 .x14 id rfl ok178 (e.readAligned _ _ ok178) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p178_2)) value178 put14 rfl (by decide) rfl
  have r178 : Recorded c (event c.base 178 (some (c.frame+16,8))) m178 m179 := by
    apply h178.recorded
    change event c.base 178 ((m178.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p178_2]; rfl
  have p179_15 : m179.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have p179_14 : m179.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ex179 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 179 m179) _ (.Regidx 15) (.Regidx 14) (.Regidx 15) .ADD (x) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p179_15)) (reg14 _ _ ((prepare_read (by decide)).trans p179_14)) (put15 _ _)
  let m180 := advanceRegister c.base 179 m179 .x15 ((x + c.a.state))
  obtain ⟨h179,l180⟩ := l179.writeReg (j:=180) e .x15 ((x + c.a.state)) rfl (by decide) rfl ex179
  have r179 : Recorded c (event c.base 179) m179 m180 := h179.recorded rfl
  have p180_2 : m180.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok180 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value180 : loadWord p m180 (c.frame+80) = y := by
    rw [readView]
    simp only [m180,m179,m178,kept_view,store_view e]
    exact val167
  let m181 := advanceRegister c.base 180 m180 .x16 (y)
  obtain ⟨h180,l181⟩ := l180.load (j:=181) (ptr:=c.frame) (a:=c.frame+80) (word:=y) e
    (.Regidx 2) (.Regidx 16) 80 .x16 id rfl ok180 (e.readAligned _ _ ok180) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p180_2)) value180 put16 rfl (by decide) rfl
  have r180 : Recorded c (event c.base 180 (some (c.frame+80,8))) m180 m181 := by
    apply h180.recorded
    change event c.base 180 ((m180.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p180_2]; rfl
  have fr179 : Same c p s m179 := Same.advance h.frame c.base 178 .x14 (c.a.state)
  have fr180 : Same c p s m180 := Same.advance fr179 c.base 179 .x15 ((x + c.a.state))
  have fr181 : Same c p s m181 := Same.advance fr180 c.base 180 .x16 (y)
  have mem : view p m181 = (view p t) := by
    simp only [m181,m180,m179,m178,kept_view,store_view e]
  have saved : Slots c s (view p m181) := by
    simp only [mem]
    exact h.saved
  refine ⟨m181,(r178 (r179 (r180 (.done _)))),⟨⟨l181.stable,fr181,saved⟩,l181.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m181,m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem dataStart (e : Boundary c p s)
    (h : At c p s t (c.base+728))
    (in4 : t.regs.get? .x14 = some (c.a.state))
    (in5 : t.regs.get? .x15 = some (x))
    (in6 : t.regs.get? .x16 = some (y))
    (val169 : (view p t).read64 (c.frame+72) = v) :
    ∃ u, Segment c.base c.caller t (dataStartEvents c) u ∧ At c p s u (c.base+736) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((c.a.state + v)) ∧
      u.regs.get? .x15 = some (x) ∧
      u.regs.get? .x16 = some (y) := by
  let m182 := t
  have l182 : Live c p s m182 182 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p182_2 : m182.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok182 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value182 : loadWord p m182 (c.frame+72) = v := by
    rw [readView]
    simp only [m182,kept_view,store_view e]
    exact val169
  let m183 := advanceRegister c.base 182 m182 .x17 (v)
  obtain ⟨h182,l183⟩ := l182.load (j:=183) (ptr:=c.frame) (a:=c.frame+72) (word:=v) e
    (.Regidx 2) (.Regidx 17) 72 .x17 id rfl ok182 (e.readAligned _ _ ok182) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p182_2)) value182 put17 rfl (by decide) rfl
  have r182 : Recorded c (event c.base 182 (some (c.frame+72,8))) m182 m183 := by
    apply h182.recorded
    change event c.base 182 ((m182.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p182_2]; rfl
  have p183_14 : m183.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p183_17 : m183.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex183 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 183 m183) _ (.Regidx 14) (.Regidx 17) (.Regidx 14) .ADD (c.a.state) (v)
    (reg14 _ _ ((prepare_read (by decide)).trans p183_14)) (reg17 _ _ ((prepare_read (by decide)).trans p183_17)) (put14 _ _)
  let m184 := advanceRegister c.base 183 m183 .x14 ((c.a.state + v))
  obtain ⟨h183,l184⟩ := l183.writeReg (j:=184) e .x14 ((c.a.state + v)) rfl (by decide) rfl ex183
  have r183 : Recorded c (event c.base 183) m183 m184 := h183.recorded rfl
  have fr183 : Same c p s m183 := Same.advance h.frame c.base 182 .x17 (v)
  have fr184 : Same c p s m184 := Same.advance fr183 c.base 183 .x14 ((c.a.state + v))
  have mem : view p m184 = (view p t) := by
    simp only [m184,m183,m182,kept_view,store_view e]
  have saved : Slots c s (view p m184) := by
    simp only [mem]
    exact h.saved
  refine ⟨m184,(r182 (r183 (.done _))),⟨⟨l184.stable,fr184,saved⟩,l184.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m184,m183,m182,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


end Libp2p.RpcMsg.RISCV64
