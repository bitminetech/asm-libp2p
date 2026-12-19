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
theorem departure (e : Boundary c p s)
    (h : At c p s t (c.base+576))
    (val143 : (view p t).read64 (c.a.state+1352) = x) :
    ∃ u, Segment c.base c.caller t (departureEvents c) u ∧ At c p s u (c.base+596) ∧
      (view p u) = (((view p t).write64 (c.frame+72) (c.a.q.now)).write64 (c.frame+80) (x)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) := by
  let m144 := t
  have l144 : Live c p s m144 144 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p144_2 : m144.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok144 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value144 : loadWord p m144 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m144,kept_view,store_view e]
    exact h.saved.state
  let m145 := advanceRegister c.base 144 m144 .x10 (c.a.state)
  obtain ⟨h144,l145⟩ := l144.load (j:=145) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok144 (e.readAligned _ _ ok144) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p144_2)) value144 put10 rfl (by decide) rfl
  have r144 : Recorded c (event c.base 144 (some (c.frame+16,8))) m144 m145 := by
    apply h144.recorded
    change event c.base 144 ((m144.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p144_2]; rfl
  have p145_2 : m145.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m145,m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok145 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value145 : loadWord p m145 (c.frame+32) = c.a.q.now := by
    rw [readView]
    simp only [m145,m144,kept_view,store_view e]
    exact h.saved.time
  let m146 := advanceRegister c.base 145 m145 .x13 (c.a.q.now)
  obtain ⟨h145,l146⟩ := l145.load (j:=146) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.q.now) e
    (.Regidx 2) (.Regidx 13) 32 .x13 id rfl ok145 (e.readAligned _ _ ok145) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p145_2)) value145 put13 rfl (by decide) rfl
  have r145 : Recorded c (event c.base 145 (some (c.frame+32,8))) m145 m146 := by
    apply h145.recorded
    change event c.base 145 ((m145.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p145_2]; rfl
  have p146_2 : m146.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p146_13 : m146.regs.get? .x13 = some (c.a.q.now) := by
    simp (disch := decide) only [m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok146 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m147 := storeAdvanced p c.base 146 m146 (c.frame+72) (c.a.q.now)
  obtain ⟨h146,l147⟩ := l146.store (j:=147) (ptr:=c.frame) (a:=c.frame+72) (word:=c.a.q.now) e
    (.Regidx 13) (.Regidx 2) 72 rfl ok146 (e.writeAligned _ ok146) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p146_2)) (reg13 _ _ ((prepare_read (by decide)).trans p146_13)) rfl
  have r146 : Recorded c (event c.base 146 (some (c.frame+72,8))) m146 m147 := by
    apply h146.recorded
    change event c.base 146 ((m146.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p146_2]; rfl
  have p147_10 : m147.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok147 : c.access (c.a.state+1352) 8 := ⟨rfl,(.inr (.config 1352 (by decide) (by decide)))⟩
  have value147 : loadWord p m147 (c.a.state+1352) = x := by
    rw [readView]
    simp only [m147,m146,m145,m144,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.state+1352) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.config 1352 (by decide) (by decide)) hy)))]
    exact val143
  let m148 := advanceRegister c.base 147 m147 .x13 (x)
  obtain ⟨h147,l148⟩ := l147.load (j:=148) (ptr:=c.a.state) (a:=c.a.state+1352) (word:=x) e
    (.Regidx 10) (.Regidx 13) 1352 .x13 id rfl ok147 (e.readAligned _ _ ok147) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p147_10)) value147 put13 rfl (by decide) rfl
  have r147 : Recorded c (event c.base 147 (some (c.a.state+1352,8))) m147 m148 := by
    apply h147.recorded
    change event c.base 147 ((m147.regs.get? .x10).map fun a => (a+1352#64,8)) = _
    rw [p147_10]; rfl
  have p148_2 : m148.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p148_13 : m148.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok148 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m149 := storeAdvanced p c.base 148 m148 (c.frame+80) (x)
  obtain ⟨h148,l149⟩ := l148.store (j:=149) (ptr:=c.frame) (a:=c.frame+80) (word:=x) e
    (.Regidx 13) (.Regidx 2) 80 rfl ok148 (e.writeAligned _ ok148) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p148_2)) (reg13 _ _ ((prepare_read (by decide)).trans p148_13)) rfl
  have r148 : Recorded c (event c.base 148 (some (c.frame+80,8))) m148 m149 := by
    apply h148.recorded
    change event c.base 148 ((m148.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p148_2]; rfl
  have fr145 : Same c p s m145 := Same.advance h.frame c.base 144 .x10 (c.a.state)
  have fr146 : Same c p s m146 := Same.advance fr145 c.base 145 .x13 (c.a.q.now)
  have fr147 : Same c p s m147 := store_frame e fr146 ok146
  have fr148 : Same c p s m148 := Same.advance fr147 c.base 147 .x13 (x)
  have fr149 : Same c p s m149 := store_frame e fr148 ok148
  have mem : view p m149 = (((view p t).write64 (c.frame+72) (c.a.q.now)).write64 (c.frame+80) (x)) := by
    simp only [m149,m148,m147,m146,m145,m144,kept_view,store_view e]
  have saved : Slots c s (view p m149) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (c.a.q.now)) 80 (by decide) (by decide) (by decide) (x))
  refine ⟨m149,(r144 (r145 (r146 (r147 (r148 (.done _)))))),⟨⟨l149.stable,fr149,saved⟩,l149.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m149,m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

theorem departArgs (e : Boundary c p s)
    (h : At c p s t (c.base+640))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (departArgsEvents c) u ∧ At c p s u (c.base+648) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.a.actions) := by
  let m160 := t
  have l160 : Live c p s m160 160 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p160_2 : m160.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m160,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex160 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 160 m160) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p160_2)) (put11 _ _)
  let m161 := advanceRegister c.base 160 m160 .x11 (c.frame+64)
  obtain ⟨h160,l161⟩ := l160.writeReg (j:=161) e .x11 (c.frame+64) rfl (by decide) rfl ex160
  have r160 : Recorded c (event c.base 160) m160 m161 := h160.recorded rfl
  have p161_2 : m161.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m161,m160,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok161 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value161 : loadWord p m161 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m161,m160,kept_view,store_view e]
    exact h.saved.actions
  let m162 := advanceRegister c.base 161 m161 .x12 (c.a.actions)
  obtain ⟨h161,l162⟩ := l161.load (j:=162) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok161 (e.readAligned _ _ ok161) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p161_2)) value161 put12 rfl (by decide) rfl
  have r161 : Recorded c (event c.base 161 (some (c.frame+24,8))) m161 m162 := by
    apply h161.recorded
    change event c.base 161 ((m161.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p161_2]; rfl
  have fr161 : Same c p s m161 := Same.advance h.frame c.base 160 .x11 (c.frame+64)
  have fr162 : Same c p s m162 := Same.advance fr161 c.base 161 .x12 (c.a.actions)
  have mem : view p m162 = (view p t) := by
    simp only [m162,m161,m160,kept_view,store_view e]
  have saved : Slots c s (view p m162) := by
    simp only [mem]
    exact h.saved
  refine ⟨m162,(r160 (r161 (.done _))),⟨⟨l162.stable,fr162,saved⟩,l162.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m162,m161,m160,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]

theorem timeTag (e : Boundary c p s)
    (h : At c p s t (c.base+748))
    (in3 : t.regs.get? .x13 = some (c.a.record))
    (val188 : (view p t).read64 (c.a.connection+24) = c.a.q.tag) :
    ∃ u, Segment c.base c.caller t (timeTagEvents c) u ∧ At c p s u (c.base+764) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = some (c.a.record) ∧
      u.regs.get? .x15 = some (c.a.q.tag) := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m187 := t
  have l187 : Live c p s m187 187 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p187_2 : m187.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m187,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok187 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value187 : loadWord p m187 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m187,kept_view,store_view e]
    exact h.saved.state
  let m188 := advanceRegister c.base 187 m187 .x10 (c.a.state)
  obtain ⟨h187,l188⟩ := l187.load (j:=188) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok187 (e.readAligned _ _ ok187) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p187_2)) value187 put10 rfl (by decide) rfl
  have r187 : Recorded c (event c.base 187 (some (c.frame+16,8))) m187 m188 := by
    apply h187.recorded
    change event c.base 187 ((m187.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p187_2]; rfl
  have p188_2 : m188.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m188,m187,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok188 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value188 : loadWord p m188 (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    simp only [m188,m187,kept_view,store_view e]
    exact h.saved.offset
  let m189 := advanceRegister c.base 188 m188 .x14 (word (conn c.a.q))
  obtain ⟨h188,l189⟩ := l188.load (j:=189) (ptr:=c.frame) (a:=c.frame+48) (word:=word (conn c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok188 (e.readAligned _ _ ok188) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p188_2)) value188 put14 rfl (by decide) rfl
  have r188 : Recorded c (event c.base 188 (some (c.frame+48,8))) m188 m189 := by
    apply h188.recorded
    change event c.base 188 ((m188.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p188_2]; rfl
  have p189_14 : m189.regs.get? .x14 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m189,m188,m187,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have p189_10 : m189.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m189,m188,m187,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ex189 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 189 m189) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (conn c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p189_14)) (reg10 _ _ ((prepare_read (by decide)).trans p189_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex189
  let m190 := advanceRegister c.base 189 m189 .x14 (c.a.connection)
  obtain ⟨h189,l190⟩ := l189.writeReg (j:=190) e .x14 (c.a.connection) rfl (by decide) rfl ex189
  have r189 : Recorded c (event c.base 189) m189 m190 := h189.recorded rfl
  have p190_14 : m190.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m190,m189,m188,m187,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok190 : c.access (c.a.connection+24) 8 := ⟨rfl,(.inr (.connField 24 (by decide) (by decide)))⟩
  have value190 : loadWord p m190 (c.a.connection+24) = c.a.q.tag := by
    rw [readView]
    simp only [m190,m189,m188,m187,kept_view,store_view e]
    exact val188
  let m191 := advanceRegister c.base 190 m190 .x15 (c.a.q.tag)
  obtain ⟨h190,l191⟩ := l190.load (j:=191) (ptr:=c.a.connection) (a:=c.a.connection+24) (word:=c.a.q.tag) e
    (.Regidx 14) (.Regidx 15) 24 .x15 id rfl ok190 (e.readAligned _ _ ok190) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p190_14)) value190 put15 rfl (by decide) rfl
  have r190 : Recorded c (event c.base 190 (some (c.a.connection+24,8))) m190 m191 := by
    apply h190.recorded
    change event c.base 190 ((m190.regs.get? .x14).map fun a => (a+24#64,8)) = _
    rw [p190_14]; rfl
  have fr188 : Same c p s m188 := Same.advance h.frame c.base 187 .x10 (c.a.state)
  have fr189 : Same c p s m189 := Same.advance fr188 c.base 188 .x14 (word (conn c.a.q))
  have fr190 : Same c p s m190 := Same.advance fr189 c.base 189 .x14 (c.a.connection)
  have fr191 : Same c p s m191 := Same.advance fr190 c.base 190 .x15 (c.a.q.tag)
  have mem : view p m191 = (view p t) := by
    simp only [m191,m190,m189,m188,m187,kept_view,store_view e]
  have saved : Slots c s (view p m191) := by
    simp only [mem]
    exact h.saved
  refine ⟨m191,(r187 (r188 (r189 (r190 (.done _))))),⟨⟨l191.stable,fr191,saved⟩,l191.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m191,m190,m189,m188,m187,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]

theorem reasonArg (e : Boundary c p s) (fits : ShellEvent.Fits (reservation c.a.q))
    (h : At c p s t (c.base+764))
    (in3 : t.regs.get? .x13 = some (c.a.record))
    (in5 : t.regs.get? .x15 = some (c.a.q.tag)) :
    ∃ u, Segment c.base c.caller t (reasonArgEvents c) u ∧ At c p s u (c.base+768) ∧
      (view p u) = ((view p t).write64 (c.a.record+16) (c.a.q.tag)) ∧
      u.regs.get? .x13 = some (c.a.record) := by
  let m191 := t
  have l191 : Live c p s m191 191 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p191_13 : m191.regs.get? .x13 = some (c.a.record) := by
    simp (disch := decide) only [m191,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in5]
  have p191_15 : m191.regs.get? .x15 = some (c.a.q.tag) := by
    simp (disch := decide) only [m191,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in5]
  have ok191 : c.writable (c.a.record+16) := (.inr (.actionField fits 16 (by decide)))
  let m192 := storeAdvanced p c.base 191 m191 (c.a.record+16) (c.a.q.tag)
  obtain ⟨h191,l192⟩ := l191.store (j:=192) (ptr:=c.a.record) (a:=c.a.record+16) (word:=c.a.q.tag) e
    (.Regidx 15) (.Regidx 13) 16 rfl ok191 (e.writeAligned _ ok191) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p191_13)) (reg15 _ _ ((prepare_read (by decide)).trans p191_15)) rfl
  have r191 : Recorded c (event c.base 191 (some (c.a.record+16,8))) m191 m192 := by
    apply h191.recorded
    change event c.base 191 ((m191.regs.get? .x13).map fun a => (a+16#64,8)) = _
    rw [p191_13]; rfl
  have fr192 : Same c p s m192 := store_frame e h.frame ok191
  have mem : view p m192 = ((view p t).write64 (c.a.record+16) (c.a.q.tag)) := by
    simp only [m192,m191,kept_view,store_view e]
  have saved : Slots c s (view p m192) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.actionField fits 16 (by decide)) (c.a.q.tag))
  refine ⟨m192,(r191 (.done _)),⟨⟨l192.stable,fr192,saved⟩,l192.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m192,m191,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in5]

theorem reasonValue (e : Boundary c p s) (fits : ShellEvent.Fits (reservation c.a.q))
    (h : At c p s t (c.base+768))
    (in3 : t.regs.get? .x13 = some (c.a.record)) :
    ∃ u, Segment c.base c.caller t (reasonValueEvents c) u ∧ At c p s u (c.base+776) ∧
      (view p u) = ((view p t).write64 (c.a.record+24) (c.a.q.reason)) := by
  let m192 := t
  have l192 : Live c p s m192 192 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p192_2 : m192.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m192,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok192 : c.access (c.frame+40) 8 := ⟨rfl,(.inl ⟨40,by decide,by decide,by decide,rfl⟩)⟩
  have value192 : loadWord p m192 (c.frame+40) = c.a.q.reason := by
    rw [readView]
    simp only [m192,kept_view,store_view e]
    exact h.saved.reason
  let m193 := advanceRegister c.base 192 m192 .x15 (c.a.q.reason)
  obtain ⟨h192,l193⟩ := l192.load (j:=193) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.q.reason) e
    (.Regidx 2) (.Regidx 15) 40 .x15 id rfl ok192 (e.readAligned _ _ ok192) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p192_2)) value192 put15 rfl (by decide) rfl
  have r192 : Recorded c (event c.base 192 (some (c.frame+40,8))) m192 m193 := by
    apply h192.recorded
    change event c.base 192 ((m192.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p192_2]; rfl
  have p193_13 : m193.regs.get? .x13 = some (c.a.record) := by
    simp (disch := decide) only [m193,m192,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have p193_15 : m193.regs.get? .x15 = some (c.a.q.reason) := by
    simp (disch := decide) only [m193,m192,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok193 : c.writable (c.a.record+24) := (.inr (.actionField fits 24 (by decide)))
  let m194 := storeAdvanced p c.base 193 m193 (c.a.record+24) (c.a.q.reason)
  obtain ⟨h193,l194⟩ := l193.store (j:=194) (ptr:=c.a.record) (a:=c.a.record+24) (word:=c.a.q.reason) e
    (.Regidx 15) (.Regidx 13) 24 rfl ok193 (e.writeAligned _ ok193) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p193_13)) (reg15 _ _ ((prepare_read (by decide)).trans p193_15)) rfl
  have r193 : Recorded c (event c.base 193 (some (c.a.record+24,8))) m193 m194 := by
    apply h193.recorded
    change event c.base 193 ((m193.regs.get? .x13).map fun a => (a+24#64,8)) = _
    rw [p193_13]; rfl
  have fr193 : Same c p s m193 := Same.advance h.frame c.base 192 .x15 (c.a.q.reason)
  have fr194 : Same c p s m194 := store_frame e fr193 ok193
  have mem : view p m194 = ((view p t).write64 (c.a.record+24) (c.a.q.reason)) := by
    simp only [m194,m193,m192,kept_view,store_view e]
  have saved : Slots c s (view p m194) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.actionField fits 24 (by decide)) (c.a.q.reason))
  refine ⟨m194,(r192 (r193 (.done _))),⟨⟨l194.stable,fr194,saved⟩,l194.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]


end Libp2p.ConnTeardown.RISCV64
