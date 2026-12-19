import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Scratch
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem readFlags (e : Boundary c p s)
    (h : At c p s t (c.base+656))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val161 : (view p t).read64 (c.a.connection+8) = c.a.q.flags) :
    ∃ u, Segment c.base c.caller t (readFlagsEvents c) u ∧ At c p s u (c.base+668) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = some (c.a.q.flags) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some ((c.a.q.flags &&& 1)) := by
  let m164 := t
  have l164 : Live c p s m164 164 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p164_14 : m164.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok164 : c.access (c.a.connection+8) 8 := ⟨rfl,(.inr (.connField 8 (by decide) (by decide)))⟩
  have value164 : loadWord p m164 (c.a.connection+8) = c.a.q.flags := by
    rw [readView]
    simp only [m164,kept_view,store_view e]
    exact val161
  let m165 := advanceRegister c.base 164 m164 .x13 (c.a.q.flags)
  obtain ⟨h164,l165⟩ := l164.load (j:=165) (ptr:=c.a.connection) (a:=c.a.connection+8) (word:=c.a.q.flags) e
    (.Regidx 14) (.Regidx 13) 8 .x13 id rfl ok164 (e.readAligned _ _ ok164) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p164_14)) value164 put13 rfl (by decide) rfl
  have r164 : Recorded c (event c.base 164 (some (c.a.connection+8,8))) m164 m165 := by
    apply h164.recorded
    change event c.base 164 ((m164.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p164_14]; rfl
  have p165_13 : m165.regs.get? .x13 = some (c.a.q.flags) := by
    simp (disch := decide) only [m165,m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex165 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 165 m165) _ (.Regidx 13) (.Regidx 15) .ADDI (c.a.q.flags) 0
    (reg13 _ _ ((prepare_read (by decide)).trans p165_13)) (put15 _ _)
  have same165 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.flags) 0 = c.a.q.flags := by
    change c.a.q.flags + 0#64 = _
    simp
  rw [same165] at ex165
  let m166 := advanceRegister c.base 165 m165 .x15 (c.a.q.flags)
  obtain ⟨h165,l166⟩ := l165.writeReg (j:=166) e .x15 (c.a.q.flags) rfl (by decide) rfl ex165
  have r165 : Recorded c (event c.base 165) m165 m166 := h165.recorded rfl
  have p166_15 : m166.regs.get? .x15 = some (c.a.q.flags) := by
    simp (disch := decide) only [m166,m165,m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex166 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 166 m166) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.flags) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p166_15)) (put15 _ _)
  let m167 := advanceRegister c.base 166 m166 .x15 ((c.a.q.flags &&& 1))
  obtain ⟨h166,l167⟩ := l166.writeReg (j:=167) e .x15 ((c.a.q.flags &&& 1)) rfl (by decide) rfl ex166
  have r166 : Recorded c (event c.base 166) m166 m167 := h166.recorded rfl
  have fr165 : Same c p s m165 := Same.advance h.frame c.base 164 .x13 (c.a.q.flags)
  have fr166 : Same c p s m166 := Same.advance fr165 c.base 165 .x15 (c.a.q.flags)
  have fr167 : Same c p s m167 := Same.advance fr166 c.base 166 .x15 ((c.a.q.flags &&& 1))
  have mem : view p m167 = (view p t) := by
    simp only [m167,m166,m165,m164,kept_view,store_view e]
  have saved : Slots c s (view p m167) := by
    simp only [mem]
    exact h.saved
  refine ⟨m167,(r164 (r165 (r166 (.done _)))),⟨⟨l167.stable,fr167,saved⟩,l167.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m167,m166,m165,m164,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]

theorem reported (e : Boundary c p s)
    (h : At c p s t (c.base+672))
    (in3 : t.regs.get? .x13 = some (c.a.q.flags))
    (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (reportedEvents c) u ∧ At c p s u (c.base+680) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = some (c.a.q.flags) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some ((c.a.q.flags &&& 256)) := by
  let m168 := t
  have l168 : Live c p s m168 168 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p168_13 : m168.regs.get? .x13 = some (c.a.q.flags) := by
    simp (disch := decide) only [m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in4]
  have ex168 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 168 m168) _ (.Regidx 13) (.Regidx 15) .ADDI (c.a.q.flags) 0
    (reg13 _ _ ((prepare_read (by decide)).trans p168_13)) (put15 _ _)
  have same168 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.flags) 0 = c.a.q.flags := by
    change c.a.q.flags + 0#64 = _
    simp
  rw [same168] at ex168
  let m169 := advanceRegister c.base 168 m168 .x15 (c.a.q.flags)
  obtain ⟨h168,l169⟩ := l168.writeReg (j:=169) e .x15 (c.a.q.flags) rfl (by decide) rfl ex168
  have r168 : Recorded c (event c.base 168) m168 m169 := h168.recorded rfl
  have p169_15 : m169.regs.get? .x15 = some (c.a.q.flags) := by
    simp (disch := decide) only [m169,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in4]
  have ex169 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 169 m169) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.flags) 256
    (reg15 _ _ ((prepare_read (by decide)).trans p169_15)) (put15 _ _)
  let m170 := advanceRegister c.base 169 m169 .x15 ((c.a.q.flags &&& 256))
  obtain ⟨h169,l170⟩ := l169.writeReg (j:=170) e .x15 ((c.a.q.flags &&& 256)) rfl (by decide) rfl ex169
  have r169 : Recorded c (event c.base 169) m169 m170 := h169.recorded rfl
  have fr169 : Same c p s m169 := Same.advance h.frame c.base 168 .x15 (c.a.q.flags)
  have fr170 : Same c p s m170 := Same.advance fr169 c.base 169 .x15 ((c.a.q.flags &&& 256))
  have mem : view p m170 = (view p t) := by
    simp only [m170,m169,m168,kept_view,store_view e]
  have saved : Slots c s (view p m170) := by
    simp only [mem]
    exact h.saved
  refine ⟨m170,(r168 (r169 (.done _))),⟨⟨l170.stable,fr170,saved⟩,l170.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m170,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in4]

theorem mark (e : Boundary c p s)
    (h : At c p s t (c.base+684))
    (in3 : t.regs.get? .x13 = some (c.a.q.flags))
    (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (markEvents c) u ∧ At c p s u (c.base+692) ∧
      (view p u) = ((view p t).write64 (c.a.connection+8) ((c.a.q.flags ||| 256))) := by
  let m171 := t
  have l171 : Live c p s m171 171 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p171_13 : m171.regs.get? .x13 = some (c.a.q.flags) := by
    simp (disch := decide) only [m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in4]
  have ex171 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 171 m171) _ (.Regidx 13) (.Regidx 13) .ORI (c.a.q.flags) 256
    (reg13 _ _ ((prepare_read (by decide)).trans p171_13)) (put13 _ _)
  let m172 := advanceRegister c.base 171 m171 .x13 ((c.a.q.flags ||| 256))
  obtain ⟨h171,l172⟩ := l171.writeReg (j:=172) e .x13 ((c.a.q.flags ||| 256)) rfl (by decide) rfl ex171
  have r171 : Recorded c (event c.base 171) m171 m172 := h171.recorded rfl
  have p172_14 : m172.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in4]
  have p172_13 : m172.regs.get? .x13 = some ((c.a.q.flags ||| 256)) := by
    simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in4]
  have ok172 : c.writable (c.a.connection+8) := (.inr (.connField 8 (by decide) (by decide)))
  let m173 := storeAdvanced p c.base 172 m172 (c.a.connection+8) ((c.a.q.flags ||| 256))
  obtain ⟨h172,l173⟩ := l172.store (j:=173) (ptr:=c.a.connection) (a:=c.a.connection+8) (word:=(c.a.q.flags ||| 256)) e
    (.Regidx 13) (.Regidx 14) 8 rfl ok172 (e.writeAligned _ ok172) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p172_14)) (reg13 _ _ ((prepare_read (by decide)).trans p172_13)) rfl
  have r172 : Recorded c (event c.base 172 (some (c.a.connection+8,8))) m172 m173 := by
    apply h172.recorded
    change event c.base 172 ((m172.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p172_14]; rfl
  have fr172 : Same c p s m172 := Same.advance h.frame c.base 171 .x13 ((c.a.q.flags ||| 256))
  have fr173 : Same c p s m173 := store_frame e fr172 ok172
  have mem : view p m173 = ((view p t).write64 (c.a.connection+8) ((c.a.q.flags ||| 256))) := by
    simp only [m173,m172,m171,kept_view,store_view e]
  have saved : Slots c s (view p m173) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.connField 8 (by decide) (by decide)) ((c.a.q.flags ||| 256)))
  refine ⟨m173,(r171 (r172 (.done _))),⟨⟨l173.stable,fr173,saved⟩,l173.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m173,m172,m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in4]

theorem sizeArg (e : Boundary c p s)
    (h : At c p s t (c.base+692)) :
    ∃ u, Segment c.base c.caller t (sizeArgEvents c) u ∧ At c p s u (c.base+708) ∧
      (view p u) = (((view p t).write64 (c.frame+64) ((32#64))).write64 (c.frame+72) ((9#64))) := by
  let m173 := t
  have l173 : Live c p s m173 173 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex173 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 173 m173) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 32
    rfl (put15 _ _)
  let m174 := advanceRegister c.base 173 m173 .x15 ((32#64))
  obtain ⟨h173,l174⟩ := l173.writeReg (j:=174) e .x15 ((32#64)) rfl (by decide) rfl ex173
  have r173 : Recorded c (event c.base 173) m173 m174 := h173.recorded rfl
  have p174_2 : m174.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m174,m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p174_15 : m174.regs.get? .x15 = some ((32#64)) := by
    simp (disch := decide) only [m174,m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok174 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m175 := storeAdvanced p c.base 174 m174 (c.frame+64) ((32#64))
  obtain ⟨h174,l175⟩ := l174.store (j:=175) (ptr:=c.frame) (a:=c.frame+64) (word:=(32#64)) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok174 (e.writeAligned _ ok174) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p174_2)) (reg15 _ _ ((prepare_read (by decide)).trans p174_15)) rfl
  have r174 : Recorded c (event c.base 174 (some (c.frame+64,8))) m174 m175 := by
    apply h174.recorded
    change event c.base 174 ((m174.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p174_2]; rfl
  have ex175 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 175 m175) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 9
    rfl (put15 _ _)
  let m176 := advanceRegister c.base 175 m175 .x15 ((9#64))
  obtain ⟨h175,l176⟩ := l175.writeReg (j:=176) e .x15 ((9#64)) rfl (by decide) rfl ex175
  have r175 : Recorded c (event c.base 175) m175 m176 := h175.recorded rfl
  have p176_2 : m176.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m176,m175,m174,m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p176_15 : m176.regs.get? .x15 = some ((9#64)) := by
    simp (disch := decide) only [m176,m175,m174,m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok176 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m177 := storeAdvanced p c.base 176 m176 (c.frame+72) ((9#64))
  obtain ⟨h176,l177⟩ := l176.store (j:=177) (ptr:=c.frame) (a:=c.frame+72) (word:=(9#64)) e
    (.Regidx 15) (.Regidx 2) 72 rfl ok176 (e.writeAligned _ ok176) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p176_2)) (reg15 _ _ ((prepare_read (by decide)).trans p176_15)) rfl
  have r176 : Recorded c (event c.base 176 (some (c.frame+72,8))) m176 m177 := by
    apply h176.recorded
    change event c.base 176 ((m176.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p176_2]; rfl
  have fr174 : Same c p s m174 := Same.advance h.frame c.base 173 .x15 ((32#64))
  have fr175 : Same c p s m175 := store_frame e fr174 ok174
  have fr176 : Same c p s m176 := Same.advance fr175 c.base 175 .x15 ((9#64))
  have fr177 : Same c p s m177 := store_frame e fr176 ok176
  have mem : view p m177 = (((view p t).write64 (c.frame+64) ((32#64))).write64 (c.frame+72) ((9#64))) := by
    simp only [m177,m176,m175,m174,m173,kept_view,store_view e]
  have saved : Slots c s (view p m177) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((32#64))) 72 (by decide) (by decide) (by decide) ((9#64)))
  refine ⟨m177,(r173 (r174 (r175 (r176 (.done _))))),⟨⟨l177.stable,fr177,saved⟩,l177.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m177,m176,m175,m174,m173,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

theorem reserveArgs (e : Boundary c p s)
    (h : At c p s t (c.base+708)) :
    ∃ u, Segment c.base c.caller t (reserveArgsEvents c) u ∧ At c p s u (c.base+716) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.actions) ∧
      u.regs.get? .x11 = some (c.frame+64) := by
  let m177 := t
  have l177 : Live c p s m177 177 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p177_2 : m177.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok177 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value177 : loadWord p m177 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m177,kept_view,store_view e]
    exact h.saved.actions
  let m178 := advanceRegister c.base 177 m177 .x10 (c.a.actions)
  obtain ⟨h177,l178⟩ := l177.load (j:=178) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 10) 24 .x10 id rfl ok177 (e.readAligned _ _ ok177) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p177_2)) value177 put10 rfl (by decide) rfl
  have r177 : Recorded c (event c.base 177 (some (c.frame+24,8))) m177 m178 := by
    apply h177.recorded
    change event c.base 177 ((m177.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p177_2]; rfl
  have p178_2 : m178.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m178,m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex178 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 178 m178) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p178_2)) (put11 _ _)
  let m179 := advanceRegister c.base 178 m178 .x11 (c.frame+64)
  obtain ⟨h178,l179⟩ := l178.writeReg (j:=179) e .x11 (c.frame+64) rfl (by decide) rfl ex178
  have r178 : Recorded c (event c.base 178) m178 m179 := h178.recorded rfl
  have fr178 : Same c p s m178 := Same.advance h.frame c.base 177 .x10 (c.a.actions)
  have fr179 : Same c p s m179 := Same.advance fr178 c.base 178 .x11 (c.frame+64)
  have mem : view p m179 = (view p t) := by
    simp only [m179,m178,m177,kept_view,store_view e]
  have saved : Slots c s (view p m179) := by
    simp only [mem]
    exact h.saved
  refine ⟨m179,(r177 (r178 (.done _))),⟨⟨l179.stable,fr179,saved⟩,l179.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m179,m178,m177,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.ConnTeardown.RISCV64
