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
theorem releaseAddress (e : Boundary c p s)
    (h : At c p s t (c.base+776))
    (val196 : (view p t).read64 (c.a.connection+128) = c.a.q.rx.offset) :
    ∃ u, Segment c.base c.caller t (releaseAddressEvents c) u ∧ At c p s u (c.base+792) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x15 = some (c.a.q.rx.offset) := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m194 := t
  have l194 : Live c p s m194 194 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p194_2 : m194.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok194 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value194 : loadWord p m194 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m194,kept_view,store_view e]
    exact h.saved.state
  let m195 := advanceRegister c.base 194 m194 .x10 (c.a.state)
  obtain ⟨h194,l195⟩ := l194.load (j:=195) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok194 (e.readAligned _ _ ok194) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p194_2)) value194 put10 rfl (by decide) rfl
  have r194 : Recorded c (event c.base 194 (some (c.frame+16,8))) m194 m195 := by
    apply h194.recorded
    change event c.base 194 ((m194.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p194_2]; rfl
  have p195_2 : m195.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok195 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value195 : loadWord p m195 (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    simp only [m195,m194,kept_view,store_view e]
    exact h.saved.offset
  let m196 := advanceRegister c.base 195 m195 .x14 (word (conn c.a.q))
  obtain ⟨h195,l196⟩ := l195.load (j:=196) (ptr:=c.frame) (a:=c.frame+48) (word:=word (conn c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok195 (e.readAligned _ _ ok195) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p195_2)) value195 put14 rfl (by decide) rfl
  have r195 : Recorded c (event c.base 195 (some (c.frame+48,8))) m195 m196 := by
    apply h195.recorded
    change event c.base 195 ((m195.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p195_2]; rfl
  have p196_14 : m196.regs.get? .x14 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m196,m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p196_10 : m196.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m196,m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex196 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 196 m196) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (conn c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p196_14)) (reg10 _ _ ((prepare_read (by decide)).trans p196_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex196
  let m197 := advanceRegister c.base 196 m196 .x14 (c.a.connection)
  obtain ⟨h196,l197⟩ := l196.writeReg (j:=197) e .x14 (c.a.connection) rfl (by decide) rfl ex196
  have r196 : Recorded c (event c.base 196) m196 m197 := h196.recorded rfl
  have p197_14 : m197.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m197,m196,m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok197 : c.access (c.a.connection+128) 8 := ⟨rfl,(.inr (.connField 128 (by decide) (by decide)))⟩
  have value197 : loadWord p m197 (c.a.connection+128) = c.a.q.rx.offset := by
    rw [readView]
    simp only [m197,m196,m195,m194,kept_view,store_view e]
    exact val196
  let m198 := advanceRegister c.base 197 m197 .x15 (c.a.q.rx.offset)
  obtain ⟨h197,l198⟩ := l197.load (j:=198) (ptr:=c.a.connection) (a:=c.a.connection+128) (word:=c.a.q.rx.offset) e
    (.Regidx 14) (.Regidx 15) 128 .x15 id rfl ok197 (e.readAligned _ _ ok197) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p197_14)) value197 put15 rfl (by decide) rfl
  have r197 : Recorded c (event c.base 197 (some (c.a.connection+128,8))) m197 m198 := by
    apply h197.recorded
    change event c.base 197 ((m197.regs.get? .x14).map fun a => (a+128#64,8)) = _
    rw [p197_14]; rfl
  have fr195 : Same c p s m195 := Same.advance h.frame c.base 194 .x10 (c.a.state)
  have fr196 : Same c p s m196 := Same.advance fr195 c.base 195 .x14 (word (conn c.a.q))
  have fr197 : Same c p s m197 := Same.advance fr196 c.base 196 .x14 (c.a.connection)
  have fr198 : Same c p s m198 := Same.advance fr197 c.base 197 .x15 (c.a.q.rx.offset)
  have mem : view p m198 = (view p t) := by
    simp only [m198,m197,m196,m195,m194,kept_view,store_view e]
  have saved : Slots c s (view p m198) := by
    simp only [mem]
    exact h.saved
  refine ⟨m198,(r194 (r195 (r196 (r197 (.done _))))),⟨⟨l198.stable,fr198,saved⟩,l198.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m198,m197,m196,m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

theorem releaseArgs (e : Boundary c p s)
    (h : At c p s t (c.base+792))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in5 : t.regs.get? .x15 = some (c.a.q.rx.offset)) :
    ∃ u, Segment c.base c.caller t (releaseArgsEvents c) u ∧ At c p s u (c.base+800) ∧
      (view p u) = ((view p t).write64 (c.frame+64) (c.a.q.rx.offset)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) := by
  let m198 := t
  have l198 : Live c p s m198 198 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p198_2 : m198.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m198,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5]
  have p198_15 : m198.regs.get? .x15 = some (c.a.q.rx.offset) := by
    simp (disch := decide) only [m198,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5]
  have ok198 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m199 := storeAdvanced p c.base 198 m198 (c.frame+64) (c.a.q.rx.offset)
  obtain ⟨h198,l199⟩ := l198.store (j:=199) (ptr:=c.frame) (a:=c.frame+64) (word:=c.a.q.rx.offset) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok198 (e.writeAligned _ ok198) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p198_2)) (reg15 _ _ ((prepare_read (by decide)).trans p198_15)) rfl
  have r198 : Recorded c (event c.base 198 (some (c.frame+64,8))) m198 m199 := by
    apply h198.recorded
    change event c.base 198 ((m198.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p198_2]; rfl
  have p199_2 : m199.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m199,m198,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5]
  have ex199 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 199 m199) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p199_2)) (put11 _ _)
  let m200 := advanceRegister c.base 199 m199 .x11 (c.frame+64)
  obtain ⟨h199,l200⟩ := l199.writeReg (j:=200) e .x11 (c.frame+64) rfl (by decide) rfl ex199
  have r199 : Recorded c (event c.base 199) m199 m200 := h199.recorded rfl
  have fr199 : Same c p s m199 := store_frame e h.frame ok198
  have fr200 : Same c p s m200 := Same.advance fr199 c.base 199 .x11 (c.frame+64)
  have mem : view p m200 = ((view p t).write64 (c.frame+64) (c.a.q.rx.offset)) := by
    simp only [m200,m199,m198,kept_view,store_view e]
  have saved : Slots c s (view p m200) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (c.a.q.rx.offset))
  refine ⟨m200,(r198 (r199 (.done _))),⟨⟨l200.stable,fr200,saved⟩,l200.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5]

theorem restoreAddress (e : Boundary c p s)
    (h : At c p s t (c.base+804)) :
    ∃ u, Segment c.base c.caller t (restoreAddressEvents c) u ∧ At c p s u (c.base+820) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some ((0#64)) := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m201 := t
  have l201 : Live c p s m201 201 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p201_2 : m201.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m201,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok201 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value201 : loadWord p m201 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m201,kept_view,store_view e]
    exact h.saved.state
  let m202 := advanceRegister c.base 201 m201 .x10 (c.a.state)
  obtain ⟨h201,l202⟩ := l201.load (j:=202) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok201 (e.readAligned _ _ ok201) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p201_2)) value201 put10 rfl (by decide) rfl
  have r201 : Recorded c (event c.base 201 (some (c.frame+16,8))) m201 m202 := by
    apply h201.recorded
    change event c.base 201 ((m201.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p201_2]; rfl
  have p202_2 : m202.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m202,m201,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok202 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value202 : loadWord p m202 (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    simp only [m202,m201,kept_view,store_view e]
    exact h.saved.offset
  let m203 := advanceRegister c.base 202 m202 .x14 (word (conn c.a.q))
  obtain ⟨h202,l203⟩ := l202.load (j:=203) (ptr:=c.frame) (a:=c.frame+48) (word:=word (conn c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok202 (e.readAligned _ _ ok202) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p202_2)) value202 put14 rfl (by decide) rfl
  have r202 : Recorded c (event c.base 202 (some (c.frame+48,8))) m202 m203 := by
    apply h202.recorded
    change event c.base 202 ((m202.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p202_2]; rfl
  have p203_14 : m203.regs.get? .x14 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m203,m202,m201,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p203_10 : m203.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m203,m202,m201,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex203 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 203 m203) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (conn c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p203_14)) (reg10 _ _ ((prepare_read (by decide)).trans p203_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex203
  let m204 := advanceRegister c.base 203 m203 .x14 (c.a.connection)
  obtain ⟨h203,l204⟩ := l203.writeReg (j:=204) e .x14 (c.a.connection) rfl (by decide) rfl ex203
  have r203 : Recorded c (event c.base 203) m203 m204 := h203.recorded rfl
  have ex204 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 204 m204) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 0
    rfl (put15 _ _)
  have same204 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same204] at ex204
  let m205 := advanceRegister c.base 204 m204 .x15 ((0#64))
  obtain ⟨h204,l205⟩ := l204.writeReg (j:=205) e .x15 ((0#64)) rfl (by decide) rfl ex204
  have r204 : Recorded c (event c.base 204) m204 m205 := h204.recorded rfl
  have fr202 : Same c p s m202 := Same.advance h.frame c.base 201 .x10 (c.a.state)
  have fr203 : Same c p s m203 := Same.advance fr202 c.base 202 .x14 (word (conn c.a.q))
  have fr204 : Same c p s m204 := Same.advance fr203 c.base 203 .x14 (c.a.connection)
  have fr205 : Same c p s m205 := Same.advance fr204 c.base 204 .x15 ((0#64))
  have mem : view p m205 = (view p t) := by
    simp only [m205,m204,m203,m202,m201,kept_view,store_view e]
  have saved : Slots c s (view p m205) := by
    simp only [mem]
    exact h.saved
  refine ⟨m205,(r201 (r202 (r203 (r204 (.done _))))),⟨⟨l205.stable,fr205,saved⟩,l205.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m205,m204,m203,m202,m201,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

theorem clearParser (e : Boundary c p s)
    (h : At c p s t (c.base+820))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some ((0#64))) :
    ∃ u, Segment c.base c.caller t (clearParserEvents c) u ∧ At c p s u (c.base+836) ∧
      (view p u) = (((((view p t).write64 (c.a.connection+128) ((0#64))).write64 (c.a.connection+136) ((0#64))).write64 (c.a.connection+152) ((0#64))).write64 (c.a.connection+1624) ((0#64))) := by
  let m205 := t
  have l205 : Live c p s m205 205 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p205_14 : m205.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have p205_15 : m205.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok205 : c.writable (c.a.connection+128) := (.inr (.connField 128 (by decide) (by decide)))
  let m206 := storeAdvanced p c.base 205 m205 (c.a.connection+128) ((0#64))
  obtain ⟨h205,l206⟩ := l205.store (j:=206) (ptr:=c.a.connection) (a:=c.a.connection+128) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 14) 128 rfl ok205 (e.writeAligned _ ok205) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p205_14)) (reg15 _ _ ((prepare_read (by decide)).trans p205_15)) rfl
  have r205 : Recorded c (event c.base 205 (some (c.a.connection+128,8))) m205 m206 := by
    apply h205.recorded
    change event c.base 205 ((m205.regs.get? .x14).map fun a => (a+128#64,8)) = _
    rw [p205_14]; rfl
  have p206_14 : m206.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m206,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have p206_15 : m206.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m206,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok206 : c.writable (c.a.connection+136) := (.inr (.connField 136 (by decide) (by decide)))
  let m207 := storeAdvanced p c.base 206 m206 (c.a.connection+136) ((0#64))
  obtain ⟨h206,l207⟩ := l206.store (j:=207) (ptr:=c.a.connection) (a:=c.a.connection+136) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 14) 136 rfl ok206 (e.writeAligned _ ok206) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p206_14)) (reg15 _ _ ((prepare_read (by decide)).trans p206_15)) rfl
  have r206 : Recorded c (event c.base 206 (some (c.a.connection+136,8))) m206 m207 := by
    apply h206.recorded
    change event c.base 206 ((m206.regs.get? .x14).map fun a => (a+136#64,8)) = _
    rw [p206_14]; rfl
  have p207_14 : m207.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m207,m206,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have p207_15 : m207.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m207,m206,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok207 : c.writable (c.a.connection+152) := (.inr (.connField 152 (by decide) (by decide)))
  let m208 := storeAdvanced p c.base 207 m207 (c.a.connection+152) ((0#64))
  obtain ⟨h207,l208⟩ := l207.store (j:=208) (ptr:=c.a.connection) (a:=c.a.connection+152) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 14) 152 rfl ok207 (e.writeAligned _ ok207) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p207_14)) (reg15 _ _ ((prepare_read (by decide)).trans p207_15)) rfl
  have r207 : Recorded c (event c.base 207 (some (c.a.connection+152,8))) m207 m208 := by
    apply h207.recorded
    change event c.base 207 ((m207.regs.get? .x14).map fun a => (a+152#64,8)) = _
    rw [p207_14]; rfl
  have p208_14 : m208.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m208,m207,m206,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have p208_15 : m208.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m208,m207,m206,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok208 : c.writable (c.a.connection+1624) := (.inr (.connField 1624 (by decide) (by decide)))
  let m209 := storeAdvanced p c.base 208 m208 (c.a.connection+1624) ((0#64))
  obtain ⟨h208,l209⟩ := l208.store (j:=209) (ptr:=c.a.connection) (a:=c.a.connection+1624) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 14) 1624 rfl ok208 (e.writeAligned _ ok208) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p208_14)) (reg15 _ _ ((prepare_read (by decide)).trans p208_15)) rfl
  have r208 : Recorded c (event c.base 208 (some (c.a.connection+1624,8))) m208 m209 := by
    apply h208.recorded
    change event c.base 208 ((m208.regs.get? .x14).map fun a => (a+1624#64,8)) = _
    rw [p208_14]; rfl
  have fr206 : Same c p s m206 := store_frame e h.frame ok205
  have fr207 : Same c p s m207 := store_frame e fr206 ok206
  have fr208 : Same c p s m208 := store_frame e fr207 ok207
  have fr209 : Same c p s m209 := store_frame e fr208 ok208
  have mem : view p m209 = (((((view p t).write64 (c.a.connection+128) ((0#64))).write64 (c.a.connection+136) ((0#64))).write64 (c.a.connection+152) ((0#64))).write64 (c.a.connection+1624) ((0#64))) := by
    simp only [m209,m208,m207,m206,m205,kept_view,store_view e]
  have saved : Slots c s (view p m209) := by
    simp only [mem]
    exact (Slots.edit e (Slots.edit e (Slots.edit e (Slots.edit e h.saved (.connField 128 (by decide) (by decide)) ((0#64))) (.connField 136 (by decide) (by decide)) ((0#64))) (.connField 152 (by decide) (by decide)) ((0#64))) (.connField 1624 (by decide) (by decide)) ((0#64)))
  refine ⟨m209,(r205 (r206 (r207 (r208 (.done _))))),⟨⟨l209.stable,fr209,saved⟩,l209.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m209,m208,m207,m206,m205,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]


end Libp2p.ConnTeardown.RISCV64
