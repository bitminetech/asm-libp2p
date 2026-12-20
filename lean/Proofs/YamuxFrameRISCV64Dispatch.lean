import Models.YamuxFrameRISCV64Events
import Proofs.YamuxFrameRISCV64Scratch
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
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
    (h : At c p s t (c.base+320))
    (val76 : (view p t).read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, Segment c.base c.caller t (getMatchEvents c) u ∧ At c p s u (c.base+324) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = some (lookup c.a.q) := by
  let m80 := t
  have l80 : Live c p s m80 80 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p80_2 : m80.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok80 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value80 : loadWord p m80 (c.frame+88) = lookup c.a.q := by
    rw [readView]
    simp only [m80,kept_view,store_view e]
    exact val76
  let m81 := advanceRegister c.base 80 m80 .x15 (lookup c.a.q)
  obtain ⟨h80,l81⟩ := l80.load (j:=81) (ptr:=c.frame) (a:=c.frame+88) (word:=lookup c.a.q) e
    (.Regidx 2) (.Regidx 15) 88 .x15 id rfl ok80 (e.readAligned _ _ ok80) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p80_2)) value80 put15 rfl (by decide) rfl
  have r80 : Recorded c (event c.base 80 (some (c.frame+88,8))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p80_2]; rfl
  have fr81 : Same c p s m81 := Same.advance h.frame c.base 80 .x15 (lookup c.a.q)
  have mem : view p m81 = (view p t) := by
    simp only [m81,m80,kept_view,store_view e]
  have saved : Slots c s (view p m81) := by
    simp only [mem]
    exact h.saved
  refine ⟨m81,(r80 (.done _)),⟨⟨l81.stable,fr81,saved⟩,l81.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem setFlags (e : Boundary c p s)
    (h : At c p s t (c.base+332))
    (in5 : t.regs.get? .x15 = some (lookup c.a.q))
    (val79 : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (val81 : (view p t).read64 (c.frame+112) = flags c.a.q) :
    ∃ u, Segment c.base c.caller t (setFlagsEvents c) u ∧ At c p s u (c.base+352) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1480) (flags c.a.q)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (lookup c.a.q) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m83 := t
  have l83 : Live c p s m83 83 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p83_2 : m83.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok83 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value83 : loadWord p m83 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m83,kept_view,store_view e]
    exact h.saved.state
  let m84 := advanceRegister c.base 83 m83 .x10 (c.a.state)
  obtain ⟨h83,l84⟩ := l83.load (j:=84) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok83 (e.readAligned _ _ ok83) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p83_2)) value83 put10 rfl (by decide) rfl
  have r83 : Recorded c (event c.base 83 (some (c.frame+16,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p83_2]; rfl
  have p84_2 : m84.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok84 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value84 : loadWord p m84 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m84,m83,kept_view,store_view e]
    exact val79
  let m85 := advanceRegister c.base 84 m84 .x14 (word (offset c.a.q))
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok84 (e.readAligned _ _ ok84) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p84_2)) value84 put14 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.frame+48,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p84_2]; rfl
  have p85_14 : m85.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have p85_10 : m85.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ex85 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 85 m85) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p85_14)) (reg10 _ _ ((prepare_read (by decide)).trans p85_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex85
  let m86 := advanceRegister c.base 85 m85 .x14 (c.a.connection)
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x14 (c.a.connection) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have p86_2 : m86.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m86,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok86 : c.access (c.frame+112) 8 := ⟨rfl,(.inl ⟨112,by decide,by decide,by decide,rfl⟩)⟩
  have value86 : loadWord p m86 (c.frame+112) = flags c.a.q := by
    rw [readView]
    simp only [m86,m85,m84,m83,kept_view,store_view e]
    exact val81
  let m87 := advanceRegister c.base 86 m86 .x16 (flags c.a.q)
  obtain ⟨h86,l87⟩ := l86.load (j:=87) (ptr:=c.frame) (a:=c.frame+112) (word:=flags c.a.q) e
    (.Regidx 2) (.Regidx 16) 112 .x16 id rfl ok86 (e.readAligned _ _ ok86) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p86_2)) value86 put16 rfl (by decide) rfl
  have r86 : Recorded c (event c.base 86 (some (c.frame+112,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p86_2]; rfl
  have p87_14 : m87.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m87,m86,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have p87_16 : m87.regs.get? .x16 = some (flags c.a.q) := by
    simp (disch := decide) only [m87,m86,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok87 : c.writable (c.a.connection+1480) := (.inr (.field (i:=1480) (by decide)))
  let m88 := storeAdvanced p c.base 87 m87 (c.a.connection+1480) (flags c.a.q)
  obtain ⟨h87,l88⟩ := l87.store (j:=88) (ptr:=c.a.connection) (a:=c.a.connection+1480) (word:=flags c.a.q) e
    (.Regidx 16) (.Regidx 14) 1480 rfl ok87 (e.writeAligned _ ok87) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p87_14)) (reg16 _ _ ((prepare_read (by decide)).trans p87_16)) rfl
  have r87 : Recorded c (event c.base 87 (some (c.a.connection+1480,8))) m87 m88 := by
    apply h87.recorded
    change event c.base 87 ((m87.regs.get? .x14).map fun a => (a+1480#64,8)) = _
    rw [p87_14]; rfl
  have fr84 : Same c p s m84 := Same.advance h.frame c.base 83 .x10 (c.a.state)
  have fr85 : Same c p s m85 := Same.advance fr84 c.base 84 .x14 (word (offset c.a.q))
  have fr86 : Same c p s m86 := Same.advance fr85 c.base 85 .x14 (c.a.connection)
  have fr87 : Same c p s m87 := Same.advance fr86 c.base 86 .x16 (flags c.a.q)
  have fr88 : Same c p s m88 := store_frame e fr87 ok87
  have mem : view p m88 = ((view p t).write64 (c.a.connection+1480) (flags c.a.q)) := by
    simp only [m88,m87,m86,m85,m84,m83,kept_view,store_view e]
  have saved : Slots c s (view p m88) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1480) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1480) (by decide)) hx))))]
  refine ⟨m88,(r83 (r84 (r85 (r86 (r87 (.done _)))))),⟨⟨l88.stable,fr88,saved⟩,l88.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m88,m87,m86,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem indexArgs (e : Boundary c p s)
    (h : At c p s t (c.base+356))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (indexArgsEvents c) u ∧ At c p s u (c.base+364) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+88) ∧
      u.regs.get? .x12 = some (c.frame+96) := by
  let m89 := t
  have l89 : Live c p s m89 89 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p89_2 : m89.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex89 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 89 m89) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 88
    (read_x2 _ _ ((prepare_read (by decide)).trans p89_2)) (put11 _ _)
  let m90 := advanceRegister c.base 89 m89 .x11 (c.frame+88)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x11 (c.frame+88) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have p90_2 : m90.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex90 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 90 m90) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 96
    (read_x2 _ _ ((prepare_read (by decide)).trans p90_2)) (put12 _ _)
  let m91 := advanceRegister c.base 90 m90 .x12 (c.frame+96)
  obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x12 (c.frame+96) rfl (by decide) rfl ex90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  have fr90 : Same c p s m90 := Same.advance h.frame c.base 89 .x11 (c.frame+88)
  have fr91 : Same c p s m91 := Same.advance fr90 c.base 90 .x12 (c.frame+96)
  have mem : view p m91 = (view p t) := by
    simp only [m91,m90,m89,kept_view,store_view e]
  have saved : Slots c s (view p m91) := by
    simp only [mem]
    exact h.saved
  refine ⟨m91,(r89 (r90 (.done _))),⟨⟨l91.stable,fr91,saved⟩,l91.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem setIndex (e : Boundary c p s)
    (h : At c p s t (c.base+368))
    (val88 : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (val90 : (view p t).read64 (c.frame+96) = index c.a.q) :
    ∃ u, Segment c.base c.caller t (setIndexEvents c) u ∧ At c p s u (c.base+388) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1464) (index c.a.q)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (index c.a.q) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m92 := t
  have l92 : Live c p s m92 92 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p92_2 : m92.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok92 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value92 : loadWord p m92 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m92,kept_view,store_view e]
    exact h.saved.state
  let m93 := advanceRegister c.base 92 m92 .x10 (c.a.state)
  obtain ⟨h92,l93⟩ := l92.load (j:=93) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok92 (e.readAligned _ _ ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p92_2)) value92 put10 rfl (by decide) rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+16,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p92_2]; rfl
  have p93_2 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok93 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value93 : loadWord p m93 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m93,m92,kept_view,store_view e]
    exact val88
  let m94 := advanceRegister c.base 93 m93 .x14 (word (offset c.a.q))
  obtain ⟨h93,l94⟩ := l93.load (j:=94) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok93 (e.readAligned _ _ ok93) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p93_2)) value93 put14 rfl (by decide) rfl
  have r93 : Recorded c (event c.base 93 (some (c.frame+48,8))) m93 m94 := by
    apply h93.recorded
    change event c.base 93 ((m93.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p93_2]; rfl
  have p94_14 : m94.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m94,m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p94_10 : m94.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m94,m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex94 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 94 m94) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p94_14)) (reg10 _ _ ((prepare_read (by decide)).trans p94_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex94
  let m95 := advanceRegister c.base 94 m94 .x14 (c.a.connection)
  obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x14 (c.a.connection) rfl (by decide) rfl ex94
  have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
  have p95_2 : m95.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m95,m94,m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok95 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value95 : loadWord p m95 (c.frame+96) = index c.a.q := by
    rw [readView]
    simp only [m95,m94,m93,m92,kept_view,store_view e]
    exact val90
  let m96 := advanceRegister c.base 95 m95 .x13 (index c.a.q)
  obtain ⟨h95,l96⟩ := l95.load (j:=96) (ptr:=c.frame) (a:=c.frame+96) (word:=index c.a.q) e
    (.Regidx 2) (.Regidx 13) 96 .x13 id rfl ok95 (e.readAligned _ _ ok95) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p95_2)) value95 put13 rfl (by decide) rfl
  have r95 : Recorded c (event c.base 95 (some (c.frame+96,8))) m95 m96 := by
    apply h95.recorded
    change event c.base 95 ((m95.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p95_2]; rfl
  have p96_14 : m96.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m96,m95,m94,m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p96_13 : m96.regs.get? .x13 = some (index c.a.q) := by
    simp (disch := decide) only [m96,m95,m94,m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok96 : c.writable (c.a.connection+1464) := (.inr (.field (i:=1464) (by decide)))
  let m97 := storeAdvanced p c.base 96 m96 (c.a.connection+1464) (index c.a.q)
  obtain ⟨h96,l97⟩ := l96.store (j:=97) (ptr:=c.a.connection) (a:=c.a.connection+1464) (word:=index c.a.q) e
    (.Regidx 13) (.Regidx 14) 1464 rfl ok96 (e.writeAligned _ ok96) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p96_14)) (reg13 _ _ ((prepare_read (by decide)).trans p96_13)) rfl
  have r96 : Recorded c (event c.base 96 (some (c.a.connection+1464,8))) m96 m97 := by
    apply h96.recorded
    change event c.base 96 ((m96.regs.get? .x14).map fun a => (a+1464#64,8)) = _
    rw [p96_14]; rfl
  have fr93 : Same c p s m93 := Same.advance h.frame c.base 92 .x10 (c.a.state)
  have fr94 : Same c p s m94 := Same.advance fr93 c.base 93 .x14 (word (offset c.a.q))
  have fr95 : Same c p s m95 := Same.advance fr94 c.base 94 .x14 (c.a.connection)
  have fr96 : Same c p s m96 := Same.advance fr95 c.base 95 .x13 (index c.a.q)
  have fr97 : Same c p s m97 := store_frame e fr96 ok96
  have mem : view p m97 = ((view p t).write64 (c.a.connection+1464) (index c.a.q)) := by
    simp only [m97,m96,m95,m94,m93,m92,kept_view,store_view e]
  have saved : Slots c s (view p m97) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨m97,(r92 (r93 (r94 (r95 (r96 (.done _)))))),⟨⟨l97.stable,fr97,saved⟩,l97.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m97,m96,m95,m94,m93,m92,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem getSlot (e : Boundary c p s)
    (h : At c p s t (c.base+388))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val92 : (view p t).read64 (c.frame+88) = lookup c.a.q)
    (val94 : (view p t).read64 (c.frame+40) = amount c.a.q)
    (val95 : (view p t).read64 (c.frame+104) = kind c.a.q) :
    ∃ u, Segment c.base c.caller t (getSlotEvents c) u ∧ At c p s u (c.base+404) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (c.a.row) ∧
      u.regs.get? .x16 = some (amount c.a.q) ∧
      u.regs.get? .x17 = some (kind c.a.q) := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  let m97 := t
  have l97 : Live c p s m97 97 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p97_2 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok97 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value97 : loadWord p m97 (c.frame+88) = lookup c.a.q := by
    rw [readView]
    simp only [m97,kept_view,store_view e]
    exact val92
  let m98 := advanceRegister c.base 97 m97 .x15 (lookup c.a.q)
  obtain ⟨h97,l98⟩ := l97.load (j:=98) (ptr:=c.frame) (a:=c.frame+88) (word:=lookup c.a.q) e
    (.Regidx 2) (.Regidx 15) 88 .x15 id rfl ok97 (e.readAligned _ _ ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p97_2)) value97 put15 rfl (by decide) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+88,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p97_2]; rfl
  have p98_15 : m98.regs.get? .x15 = some (lookup c.a.q) := by
    simp (disch := decide) only [m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p98_10 : m98.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex98 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 98 m98) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) .ADD (lookup c.a.q) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p98_15)) (reg10 _ _ ((prepare_read (by decide)).trans p98_10)) (put15 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex98
  let m99 := advanceRegister c.base 98 m98 .x15 (c.a.row)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x15 (c.a.row) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have p99_2 : m99.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok99 : c.access (c.frame+40) 8 := ⟨rfl,(.inl ⟨40,by decide,by decide,by decide,rfl⟩)⟩
  have value99 : loadWord p m99 (c.frame+40) = amount c.a.q := by
    rw [readView]
    simp only [m99,m98,m97,kept_view,store_view e]
    exact val94
  let m100 := advanceRegister c.base 99 m99 .x16 (amount c.a.q)
  obtain ⟨h99,l100⟩ := l99.load (j:=100) (ptr:=c.frame) (a:=c.frame+40) (word:=amount c.a.q) e
    (.Regidx 2) (.Regidx 16) 40 .x16 id rfl ok99 (e.readAligned _ _ ok99) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p99_2)) value99 put16 rfl (by decide) rfl
  have r99 : Recorded c (event c.base 99 (some (c.frame+40,8))) m99 m100 := by
    apply h99.recorded
    change event c.base 99 ((m99.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p99_2]; rfl
  have p100_2 : m100.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m100,m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok100 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value100 : loadWord p m100 (c.frame+104) = kind c.a.q := by
    rw [readView]
    simp only [m100,m99,m98,m97,kept_view,store_view e]
    exact val95
  let m101 := advanceRegister c.base 100 m100 .x17 (kind c.a.q)
  obtain ⟨h100,l101⟩ := l100.load (j:=101) (ptr:=c.frame) (a:=c.frame+104) (word:=kind c.a.q) e
    (.Regidx 2) (.Regidx 17) 104 .x17 id rfl ok100 (e.readAligned _ _ ok100) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p100_2)) value100 put17 rfl (by decide) rfl
  have r100 : Recorded c (event c.base 100 (some (c.frame+104,8))) m100 m101 := by
    apply h100.recorded
    change event c.base 100 ((m100.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p100_2]; rfl
  have fr98 : Same c p s m98 := Same.advance h.frame c.base 97 .x15 (lookup c.a.q)
  have fr99 : Same c p s m99 := Same.advance fr98 c.base 98 .x15 (c.a.row)
  have fr100 : Same c p s m100 := Same.advance fr99 c.base 99 .x16 (amount c.a.q)
  have fr101 : Same c p s m101 := Same.advance fr100 c.base 100 .x17 (kind c.a.q)
  have mem : view p m101 = (view p t) := by
    simp only [m101,m100,m99,m98,m97,kept_view,store_view e]
  have saved : Slots c s (view p m101) := by
    simp only [mem]
    exact h.saved
  refine ⟨m101,(r97 (r98 (r99 (r100 (.done _))))),⟨⟨l101.stable,fr101,saved⟩,l101.pc,?_⟩,mem,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m101,m100,m99,m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]


end Libp2p.YamuxFrame.RISCV64
