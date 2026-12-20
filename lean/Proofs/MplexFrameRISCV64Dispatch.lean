import Models.MplexFrameRISCV64Events
import Proofs.MplexFrameRISCV64Scratch
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem getMatch (e : Boundary c p s)
    (h : At c p s t (c.base+144))
    (val34 : (view p t).read64 (c.a.input+8) = c.a.q.header)
    (val36 : (view p t).read64 (c.frame+88) = x) :
    ∃ u, Segment c.base c.caller t (getMatchEvents c) u ∧ At c p s u (c.base+160) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((c.a.q.header &&& 7)) := by
  let m36 := t
  have l36 : Live c p s m36 36 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok36 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value36 : loadWord p m36 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m36,kept_view,store_view e]
    exact h.saved.input
  let m37 := advanceRegister c.base 36 m36 .x11 (c.a.input)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok36 (e.readAligned _ _ ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) value36 put11 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+56,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p36_2]; rfl
  have p37_11 : m37.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok37 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .header)⟩
  have value37 : loadWord p m37 (c.a.input+8) = c.a.q.header := by
    rw [readView]
    simp only [m37,m36,kept_view,store_view e]
    exact val34
  let m38 := advanceRegister c.base 37 m37 .x15 (c.a.q.header)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.a.input) (a:=c.a.input+8) (word:=c.a.q.header) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok37 (e.readAligned _ _ ok37) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p37_11)) value37 put15 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.a.input+8,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p37_11]; rfl
  have p38_15 : m38.regs.get? .x15 = some (c.a.q.header) := by
    simp (disch := decide) only [m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex38 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 38 m38) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.header) 7
    (reg15 _ _ ((prepare_read (by decide)).trans p38_15)) (put15 _ _)
  let m39 := advanceRegister c.base 38 m38 .x15 ((c.a.q.header &&& 7))
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x15 ((c.a.q.header &&& 7)) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have p39_2 : m39.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok39 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value39 : loadWord p m39 (c.frame+88) = x := by
    rw [readView]
    simp only [m39,m38,m37,m36,kept_view,store_view e]
    exact val36
  let m40 := advanceRegister c.base 39 m39 .x14 (x)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=c.frame) (a:=c.frame+88) (word:=x) e
    (.Regidx 2) (.Regidx 14) 88 .x14 id rfl ok39 (e.readAligned _ _ ok39) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p39_2)) value39 put14 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.frame+88,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p39_2]; rfl
  have fr37 : Same c p s m37 := Same.advance h.frame c.base 36 .x11 (c.a.input)
  have fr38 : Same c p s m38 := Same.advance fr37 c.base 37 .x15 (c.a.q.header)
  have fr39 : Same c p s m39 := Same.advance fr38 c.base 38 .x15 ((c.a.q.header &&& 7))
  have fr40 : Same c p s m40 := Same.advance fr39 c.base 39 .x14 (x)
  have mem : view p m40 = (view p t) := by
    simp only [m40,m39,m38,m37,m36,kept_view,store_view e]
  have saved : Slots c s (view p m40) := by
    simp only [mem]
    exact h.saved
  refine ⟨m40,(r36 (r37 (r38 (r39 (.done _))))),⟨⟨l40.stable,fr40,saved⟩,l40.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem createArgs (e : Boundary c p s)
    (h : At c p s t (c.base+168))
    (val40 : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment c.base c.caller t (createArgsEvents c) u ∧ At c p s u (c.base+188) ∧
      (view p u) = ((view p t).write64 (c.frame+64) (word (offset c.a.q))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.frame+88) := by
  let m42 := t
  have l42 : Live c p s m42 42 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok42 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value42 : loadWord p m42 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m42,kept_view,store_view e]
    exact h.saved.state
  let m43 := advanceRegister c.base 42 m42 .x10 (c.a.state)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok42 (e.readAligned _ _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) value42 put10 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+16,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p42_2]; rfl
  have p43_2 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok43 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value43 : loadWord p m43 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m43,m42,kept_view,store_view e]
    exact val40
  let m44 := advanceRegister c.base 43 m43 .x14 (word (offset c.a.q))
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok43 (e.readAligned _ _ ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p43_2)) value43 put14 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+48,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p43_2]; rfl
  have p44_2 : m44.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m44,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p44_14 : m44.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m44,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok44 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m45 := storeAdvanced p c.base 44 m44 (c.frame+64) (word (offset c.a.q))
  obtain ⟨h44,l45⟩ := l44.store (j:=45) (ptr:=c.frame) (a:=c.frame+64) (word:=word (offset c.a.q)) e
    (.Regidx 14) (.Regidx 2) 64 rfl ok44 (e.writeAligned _ ok44) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p44_2)) (reg14 _ _ ((prepare_read (by decide)).trans p44_14)) rfl
  have r44 : Recorded c (event c.base 44 (some (c.frame+64,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p44_2]; rfl
  have p45_2 : m45.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m45,m44,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex45 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 45 m45) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p45_2)) (put11 _ _)
  let m46 := advanceRegister c.base 45 m45 .x11 (c.frame+64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x11 (c.frame+64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have p46_2 : m46.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex46 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 46 m46) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 88
    (read_x2 _ _ ((prepare_read (by decide)).trans p46_2)) (put12 _ _)
  let m47 := advanceRegister c.base 46 m46 .x12 (c.frame+88)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x12 (c.frame+88) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have fr43 : Same c p s m43 := Same.advance h.frame c.base 42 .x10 (c.a.state)
  have fr44 : Same c p s m44 := Same.advance fr43 c.base 43 .x14 (word (offset c.a.q))
  have fr45 : Same c p s m45 := store_frame e fr44 ok44
  have fr46 : Same c p s m46 := Same.advance fr45 c.base 45 .x11 (c.frame+64)
  have fr47 : Same c p s m47 := Same.advance fr46 c.base 46 .x12 (c.frame+88)
  have mem : view p m47 = ((view p t).write64 (c.frame+64) (word (offset c.a.q))) := by
    simp only [m47,m46,m45,m44,m43,m42,kept_view,store_view e]
  have saved : Slots c s (view p m47) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (word (offset c.a.q)))
  refine ⟨m47,(r42 (r43 (r44 (r45 (r46 (.done _)))))),⟨⟨l47.stable,fr47,saved⟩,l47.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m47,m46,m45,m44,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem getSlot (e : Boundary c p s)
    (h : At c p s t (c.base+192))
    (val45 : (view p t).read64 (c.frame+88) = x) :
    ∃ u, Segment c.base c.caller t (getSlotEvents c) u ∧ At c p s u (c.base+196) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m48 := t
  have l48 : Live c p s m48 48 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p48_2 : m48.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok48 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value48 : loadWord p m48 (c.frame+88) = x := by
    rw [readView]
    simp only [m48,kept_view,store_view e]
    exact val45
  let m49 := advanceRegister c.base 48 m48 .x14 (x)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.frame) (a:=c.frame+88) (word:=x) e
    (.Regidx 2) (.Regidx 14) 88 .x14 id rfl ok48 (e.readAligned _ _ ok48) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p48_2)) value48 put14 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+88,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p48_2]; rfl
  have fr49 : Same c p s m49 := Same.advance h.frame c.base 48 .x14 (x)
  have mem : view p m49 = (view p t) := by
    simp only [m49,m48,kept_view,store_view e]
  have saved : Slots c s (view p m49) := by
    simp only [mem]
    exact h.saved
  refine ⟨m49,(r48 (.done _)),⟨⟨l49.stable,fr49,saved⟩,l49.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem resetWords (e : Boundary c p s)
    (h : At c p s t (c.base+200))
    (val48 : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (val51 : (view p t).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment c.base c.caller t (resetWordsEvents c) u ∧ At c p s u (c.base+236) ∧
      (view p u) = (((view p t).write64 (c.frame+64) ((c.a.q.header + 5))).write64 (c.frame+72) ((c.a.connection + 1632))) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m50 := t
  have l50 : Live c p s m50 50 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p50_2 : m50.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok50 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value50 : loadWord p m50 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m50,kept_view,store_view e]
    exact h.saved.state
  let m51 := advanceRegister c.base 50 m50 .x10 (c.a.state)
  obtain ⟨h50,l51⟩ := l50.load (j:=51) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok50 (e.readAligned _ _ ok50) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p50_2)) value50 put10 rfl (by decide) rfl
  have r50 : Recorded c (event c.base 50 (some (c.frame+16,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p50_2]; rfl
  have p51_2 : m51.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok51 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value51 : loadWord p m51 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m51,m50,kept_view,store_view e]
    exact val48
  let m52 := advanceRegister c.base 51 m51 .x14 (word (offset c.a.q))
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok51 (e.readAligned _ _ ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p51_2)) value51 put14 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+48,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p51_2]; rfl
  have p52_14 : m52.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p52_10 : m52.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex52 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 52 m52) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p52_14)) (reg10 _ _ ((prepare_read (by decide)).trans p52_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex52
  let m53 := advanceRegister c.base 52 m52 .x14 (c.a.connection)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x14 (c.a.connection) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have p53_2 : m53.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok53 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value53 : loadWord p m53 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m53,m52,m51,m50,kept_view,store_view e]
    exact h.saved.input
  let m54 := advanceRegister c.base 53 m53 .x11 (c.a.input)
  obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok53 (e.readAligned _ _ ok53) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p53_2)) value53 put11 rfl (by decide) rfl
  have r53 : Recorded c (event c.base 53 (some (c.frame+56,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p53_2]; rfl
  have p54_11 : m54.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok54 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .header)⟩
  have value54 : loadWord p m54 (c.a.input+8) = c.a.q.header := by
    rw [readView]
    simp only [m54,m53,m52,m51,m50,kept_view,store_view e]
    exact val51
  let m55 := advanceRegister c.base 54 m54 .x15 (c.a.q.header)
  obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.a.input) (a:=c.a.input+8) (word:=c.a.q.header) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok54 (e.readAligned _ _ ok54) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p54_11)) value54 put15 rfl (by decide) rfl
  have r54 : Recorded c (event c.base 54 (some (c.a.input+8,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p54_11]; rfl
  have p55_15 : m55.regs.get? .x15 = some (c.a.q.header) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex55 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 55 m55) _ (.Regidx 15) (.Regidx 15) .ADDI (c.a.q.header) 5
    (reg15 _ _ ((prepare_read (by decide)).trans p55_15)) (put15 _ _)
  let m56 := advanceRegister c.base 55 m55 .x15 ((c.a.q.header + 5))
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x15 ((c.a.q.header + 5)) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have p56_2 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p56_15 : m56.regs.get? .x15 = some ((c.a.q.header + 5)) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok56 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m57 := storeAdvanced p c.base 56 m56 (c.frame+64) ((c.a.q.header + 5))
  obtain ⟨h56,l57⟩ := l56.store (j:=57) (ptr:=c.frame) (a:=c.frame+64) (word:=(c.a.q.header + 5)) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok56 (e.writeAligned _ ok56) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p56_2)) (reg15 _ _ ((prepare_read (by decide)).trans p56_15)) rfl
  have r56 : Recorded c (event c.base 56 (some (c.frame+64,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p56_2]; rfl
  have p57_14 : m57.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex57 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 57 m57) _ (.Regidx 14) (.Regidx 14) .ADDI (c.a.connection) 1632
    (reg14 _ _ ((prepare_read (by decide)).trans p57_14)) (put14 _ _)
  let m58 := advanceRegister c.base 57 m57 .x14 ((c.a.connection + 1632))
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x14 ((c.a.connection + 1632)) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have p58_2 : m58.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p58_14 : m58.regs.get? .x14 = some ((c.a.connection + 1632)) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok58 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m59 := storeAdvanced p c.base 58 m58 (c.frame+72) ((c.a.connection + 1632))
  obtain ⟨h58,l59⟩ := l58.store (j:=59) (ptr:=c.frame) (a:=c.frame+72) (word:=(c.a.connection + 1632)) e
    (.Regidx 14) (.Regidx 2) 72 rfl ok58 (e.writeAligned _ ok58) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p58_2)) (reg14 _ _ ((prepare_read (by decide)).trans p58_14)) rfl
  have r58 : Recorded c (event c.base 58 (some (c.frame+72,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p58_2]; rfl
  have fr51 : Same c p s m51 := Same.advance h.frame c.base 50 .x10 (c.a.state)
  have fr52 : Same c p s m52 := Same.advance fr51 c.base 51 .x14 (word (offset c.a.q))
  have fr53 : Same c p s m53 := Same.advance fr52 c.base 52 .x14 (c.a.connection)
  have fr54 : Same c p s m54 := Same.advance fr53 c.base 53 .x11 (c.a.input)
  have fr55 : Same c p s m55 := Same.advance fr54 c.base 54 .x15 (c.a.q.header)
  have fr56 : Same c p s m56 := Same.advance fr55 c.base 55 .x15 ((c.a.q.header + 5))
  have fr57 : Same c p s m57 := store_frame e fr56 ok56
  have fr58 : Same c p s m58 := Same.advance fr57 c.base 57 .x14 ((c.a.connection + 1632))
  have fr59 : Same c p s m59 := store_frame e fr58 ok58
  have mem : view p m59 = (((view p t).write64 (c.frame+64) ((c.a.q.header + 5))).write64 (c.frame+72) ((c.a.connection + 1632))) := by
    simp only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,kept_view,store_view e]
  have saved : Slots c s (view p m59) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((c.a.q.header + 5))) 72 (by decide) (by decide) (by decide) ((c.a.connection + 1632)))
  refine ⟨m59,(r50 (r51 (r52 (r53 (r54 (r55 (r56 (r57 (r58 (.done _)))))))))),⟨⟨l59.stable,fr59,saved⟩,l59.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem resetArgs (e : Boundary c p s)
    (h : At c p s t (c.base+236))
    (val56 : (view p t).read64 (c.frame+72) = x) :
    ∃ u, Segment c.base c.caller t (resetArgsEvents c) u ∧ At c p s u (c.base+244) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (x) ∧
      u.regs.get? .x11 = some (c.frame+64) := by
  let m59 := t
  have l59 : Live c p s m59 59 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p59_2 : m59.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok59 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value59 : loadWord p m59 (c.frame+72) = x := by
    rw [readView]
    simp only [m59,kept_view,store_view e]
    exact val56
  let m60 := advanceRegister c.base 59 m59 .x10 (x)
  obtain ⟨h59,l60⟩ := l59.load (j:=60) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 2) (.Regidx 10) 72 .x10 id rfl ok59 (e.readAligned _ _ ok59) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p59_2)) value59 put10 rfl (by decide) rfl
  have r59 : Recorded c (event c.base 59 (some (c.frame+72,8))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p59_2]; rfl
  have p60_2 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex60 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 60 m60) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p60_2)) (put11 _ _)
  let m61 := advanceRegister c.base 60 m60 .x11 (c.frame+64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x11 (c.frame+64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have fr60 : Same c p s m60 := Same.advance h.frame c.base 59 .x10 (x)
  have fr61 : Same c p s m61 := Same.advance fr60 c.base 60 .x11 (c.frame+64)
  have mem : view p m61 = (view p t) := by
    simp only [m61,m60,m59,kept_view,store_view e]
  have saved : Slots c s (view p m61) := by
    simp only [mem]
    exact h.saved
  refine ⟨m61,(r59 (r60 (.done _))),⟨⟨l61.stable,fr61,saved⟩,l61.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m61,m60,m59,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem indexArgs (e : Boundary c p s)
    (h : At c p s t (c.base+256)) :
    ∃ u, Segment c.base c.caller t (indexArgsEvents c) u ∧ At c p s u (c.base+268) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+88) ∧
      u.regs.get? .x12 = some (c.frame+96) := by
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p64_2 : m64.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok64 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value64 : loadWord p m64 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m64,kept_view,store_view e]
    exact h.saved.state
  let m65 := advanceRegister c.base 64 m64 .x10 (c.a.state)
  obtain ⟨h64,l65⟩ := l64.load (j:=65) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok64 (e.readAligned _ _ ok64) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p64_2)) value64 put10 rfl (by decide) rfl
  have r64 : Recorded c (event c.base 64 (some (c.frame+16,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p64_2]; rfl
  have p65_2 : m65.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex65 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 65 m65) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 88
    (read_x2 _ _ ((prepare_read (by decide)).trans p65_2)) (put11 _ _)
  let m66 := advanceRegister c.base 65 m65 .x11 (c.frame+88)
  obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x11 (c.frame+88) rfl (by decide) rfl ex65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have p66_2 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 96
    (read_x2 _ _ ((prepare_read (by decide)).trans p66_2)) (put12 _ _)
  let m67 := advanceRegister c.base 66 m66 .x12 (c.frame+96)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x12 (c.frame+96) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have fr65 : Same c p s m65 := Same.advance h.frame c.base 64 .x10 (c.a.state)
  have fr66 : Same c p s m66 := Same.advance fr65 c.base 65 .x11 (c.frame+88)
  have fr67 : Same c p s m67 := Same.advance fr66 c.base 66 .x12 (c.frame+96)
  have mem : view p m67 = (view p t) := by
    simp only [m67,m66,m65,m64,kept_view,store_view e]
  have saved : Slots c s (view p m67) := by
    simp only [mem]
    exact h.saved
  refine ⟨m67,(r64 (r65 (r66 (.done _)))),⟨⟨l67.stable,fr67,saved⟩,l67.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem setIndex (e : Boundary c p s)
    (h : At c p s t (c.base+272))
    (val67 : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (val69 : (view p t).read64 (c.frame+96) = x) :
    ∃ u, Segment c.base c.caller t (setIndexEvents c) u ∧ At c p s u (c.base+292) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1464) (x)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m68 := t
  have l68 : Live c p s m68 68 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p68_2 : m68.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok68 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value68 : loadWord p m68 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m68,kept_view,store_view e]
    exact h.saved.state
  let m69 := advanceRegister c.base 68 m68 .x10 (c.a.state)
  obtain ⟨h68,l69⟩ := l68.load (j:=69) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok68 (e.readAligned _ _ ok68) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p68_2)) value68 put10 rfl (by decide) rfl
  have r68 : Recorded c (event c.base 68 (some (c.frame+16,8))) m68 m69 := by
    apply h68.recorded
    change event c.base 68 ((m68.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p68_2]; rfl
  have p69_2 : m69.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok69 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value69 : loadWord p m69 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m69,m68,kept_view,store_view e]
    exact val67
  let m70 := advanceRegister c.base 69 m69 .x14 (word (offset c.a.q))
  obtain ⟨h69,l70⟩ := l69.load (j:=70) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok69 (e.readAligned _ _ ok69) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p69_2)) value69 put14 rfl (by decide) rfl
  have r69 : Recorded c (event c.base 69 (some (c.frame+48,8))) m69 m70 := by
    apply h69.recorded
    change event c.base 69 ((m69.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p69_2]; rfl
  have p70_14 : m70.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p70_10 : m70.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex70 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 70 m70) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p70_14)) (reg10 _ _ ((prepare_read (by decide)).trans p70_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex70
  let m71 := advanceRegister c.base 70 m70 .x14 (c.a.connection)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x14 (c.a.connection) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have p71_2 : m71.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m71,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok71 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value71 : loadWord p m71 (c.frame+96) = x := by
    rw [readView]
    simp only [m71,m70,m69,m68,kept_view,store_view e]
    exact val69
  let m72 := advanceRegister c.base 71 m71 .x13 (x)
  obtain ⟨h71,l72⟩ := l71.load (j:=72) (ptr:=c.frame) (a:=c.frame+96) (word:=x) e
    (.Regidx 2) (.Regidx 13) 96 .x13 id rfl ok71 (e.readAligned _ _ ok71) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p71_2)) value71 put13 rfl (by decide) rfl
  have r71 : Recorded c (event c.base 71 (some (c.frame+96,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p71_2]; rfl
  have p72_14 : m72.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p72_13 : m72.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok72 : c.writable (c.a.connection+1464) := (.inr (.field (i:=1464) (by decide)))
  let m73 := storeAdvanced p c.base 72 m72 (c.a.connection+1464) (x)
  obtain ⟨h72,l73⟩ := l72.store (j:=73) (ptr:=c.a.connection) (a:=c.a.connection+1464) (word:=x) e
    (.Regidx 13) (.Regidx 14) 1464 rfl ok72 (e.writeAligned _ ok72) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p72_14)) (reg13 _ _ ((prepare_read (by decide)).trans p72_13)) rfl
  have r72 : Recorded c (event c.base 72 (some (c.a.connection+1464,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x14).map fun a => (a+1464#64,8)) = _
    rw [p72_14]; rfl
  have fr69 : Same c p s m69 := Same.advance h.frame c.base 68 .x10 (c.a.state)
  have fr70 : Same c p s m70 := Same.advance fr69 c.base 69 .x14 (word (offset c.a.q))
  have fr71 : Same c p s m71 := Same.advance fr70 c.base 70 .x14 (c.a.connection)
  have fr72 : Same c p s m72 := Same.advance fr71 c.base 71 .x13 (x)
  have fr73 : Same c p s m73 := store_frame e fr72 ok72
  have mem : view p m73 = ((view p t).write64 (c.a.connection+1464) (x)) := by
    simp only [m73,m72,m71,m70,m69,m68,kept_view,store_view e]
  have saved : Slots c s (view p m73) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨m73,(r68 (r69 (r70 (r71 (r72 (.done _)))))),⟨⟨l73.stable,fr73,saved⟩,l73.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m73,m72,m71,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem dataFlag (e : Boundary c p s)
    (h : At c p s t (c.base+292))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val72 : (view p t).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment c.base c.caller t (dataFlagEvents c) u ∧ At c p s u (c.base+304) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some ((c.a.q.header &&& 7)) := by
  let m73 := t
  have l73 : Live c p s m73 73 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p73_2 : m73.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m73,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok73 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value73 : loadWord p m73 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m73,kept_view,store_view e]
    exact h.saved.input
  let m74 := advanceRegister c.base 73 m73 .x11 (c.a.input)
  obtain ⟨h73,l74⟩ := l73.load (j:=74) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok73 (e.readAligned _ _ ok73) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p73_2)) value73 put11 rfl (by decide) rfl
  have r73 : Recorded c (event c.base 73 (some (c.frame+56,8))) m73 m74 := by
    apply h73.recorded
    change event c.base 73 ((m73.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p73_2]; rfl
  have p74_11 : m74.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m74,m73,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok74 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .header)⟩
  have value74 : loadWord p m74 (c.a.input+8) = c.a.q.header := by
    rw [readView]
    simp only [m74,m73,kept_view,store_view e]
    exact val72
  let m75 := advanceRegister c.base 74 m74 .x15 (c.a.q.header)
  obtain ⟨h74,l75⟩ := l74.load (j:=75) (ptr:=c.a.input) (a:=c.a.input+8) (word:=c.a.q.header) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok74 (e.readAligned _ _ ok74) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p74_11)) value74 put15 rfl (by decide) rfl
  have r74 : Recorded c (event c.base 74 (some (c.a.input+8,8))) m74 m75 := by
    apply h74.recorded
    change event c.base 74 ((m74.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p74_11]; rfl
  have p75_15 : m75.regs.get? .x15 = some (c.a.q.header) := by
    simp (disch := decide) only [m75,m74,m73,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex75 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 75 m75) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.header) 7
    (reg15 _ _ ((prepare_read (by decide)).trans p75_15)) (put15 _ _)
  let m76 := advanceRegister c.base 75 m75 .x15 ((c.a.q.header &&& 7))
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x15 ((c.a.q.header &&& 7)) rfl (by decide) rfl ex75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have fr74 : Same c p s m74 := Same.advance h.frame c.base 73 .x11 (c.a.input)
  have fr75 : Same c p s m75 := Same.advance fr74 c.base 74 .x15 (c.a.q.header)
  have fr76 : Same c p s m76 := Same.advance fr75 c.base 75 .x15 ((c.a.q.header &&& 7))
  have mem : view p m76 = (view p t) := by
    simp only [m76,m75,m74,m73,kept_view,store_view e]
  have saved : Slots c s (view p m76) := by
    simp only [mem]
    exact h.saved
  refine ⟨m76,(r73 (r74 (r75 (.done _)))),⟨⟨l76.stable,fr76,saved⟩,l76.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m76,m75,m74,m73,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]


theorem dataLength (e : Boundary c p s)
    (h : At c p s t (c.base+312))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val75 : (view p t).read64 (c.a.input+16) = c.a.q.length) :
    ∃ u, Segment c.base c.caller t (dataLengthEvents c) u ∧ At c p s u (c.base+316) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (c.a.q.length) := by
  let m78 := t
  have l78 : Live c p s m78 78 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p78_11 : m78.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4]
  have ok78 : c.access (c.a.input+16) 8 := ⟨rfl,(.inr .length)⟩
  have value78 : loadWord p m78 (c.a.input+16) = c.a.q.length := by
    rw [readView]
    simp only [m78,kept_view,store_view e]
    exact val75
  let m79 := advanceRegister c.base 78 m78 .x16 (c.a.q.length)
  obtain ⟨h78,l79⟩ := l78.load (j:=79) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.length) e
    (.Regidx 11) (.Regidx 16) 16 .x16 id rfl ok78 (e.readAligned _ _ ok78) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p78_11)) value78 put16 rfl (by decide) rfl
  have r78 : Recorded c (event c.base 78 (some (c.a.input+16,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p78_11]; rfl
  have fr79 : Same c p s m79 := Same.advance h.frame c.base 78 .x16 (c.a.q.length)
  have mem : view p m79 = (view p t) := by
    simp only [m79,m78,kept_view,store_view e]
  have saved : Slots c s (view p m79) := by
    simp only [mem]
    exact h.saved
  refine ⟨m79,(r78 (.done _)),⟨⟨l79.stable,fr79,saved⟩,l79.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4]


theorem dropIndex (e : Boundary c p s)
    (h : At c p s t (c.base+320))
    (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (dropIndexEvents c) u ∧ At c p s u (c.base+328) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1464) ((-1#64))) := by
  let m80 := t
  have l80 : Live c p s m80 80 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex80 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 80 m80) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 4095
    rfl (put16 _ _)
  let m81 := advanceRegister c.base 80 m80 .x16 ((-1#64))
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x16 ((-1#64)) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have p81_14 : m81.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p81_16 : m81.regs.get? .x16 = some ((-1#64)) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok81 : c.writable (c.a.connection+1464) := (.inr (.field (i:=1464) (by decide)))
  let m82 := storeAdvanced p c.base 81 m81 (c.a.connection+1464) ((-1#64))
  obtain ⟨h81,l82⟩ := l81.store (j:=82) (ptr:=c.a.connection) (a:=c.a.connection+1464) (word:=(-1#64)) e
    (.Regidx 16) (.Regidx 14) 1464 rfl ok81 (e.writeAligned _ ok81) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p81_14)) (reg16 _ _ ((prepare_read (by decide)).trans p81_16)) rfl
  have r81 : Recorded c (event c.base 81 (some (c.a.connection+1464,8))) m81 m82 := by
    apply h81.recorded
    change event c.base 81 ((m81.regs.get? .x14).map fun a => (a+1464#64,8)) = _
    rw [p81_14]; rfl
  have fr81 : Same c p s m81 := Same.advance h.frame c.base 80 .x16 ((-1#64))
  have fr82 : Same c p s m82 := store_frame e fr81 ok81
  have mem : view p m82 = ((view p t).write64 (c.a.connection+1464) ((-1#64))) := by
    simp only [m82,m81,m80,kept_view,store_view e]
  have saved : Slots c s (view p m82) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨m82,(r80 (r81 (.done _))),⟨⟨l82.stable,fr82,saved⟩,l82.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.MplexFrame.RISCV64
