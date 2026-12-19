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
theorem readHead (e : Boundary c p s)
    (h : At c p s t (c.base+40))
    (val12 : (view p t).read64 (c.a.connection+1520) = x) :
    ∃ u, Segment c.base c.caller t (readHeadEvents c) u ∧ At c p s u (c.base+56) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m10 := t
  have l10 : Live c p s m10 10 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p10_2 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok10 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value10 : loadWord p m10 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m10,kept_view,store_view e]
    exact h.saved.state
  let m11 := advanceRegister c.base 10 m10 .x10 (c.a.state)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok10 (e.readAligned _ _ ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p10_2)) value10 put10 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p10_2]; rfl
  have p11_2 : m11.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok11 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value11 : loadWord p m11 (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    simp only [m11,m10,kept_view,store_view e]
    exact h.saved.offset
  let m12 := advanceRegister c.base 11 m11 .x14 (word (conn c.a.q))
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.frame) (a:=c.frame+48) (word:=word (conn c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok11 (e.readAligned _ _ ok11) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p11_2)) value11 put14 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+48,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p11_2]; rfl
  have p12_14 : m12.regs.get? .x14 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p12_10 : m12.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex12 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 12 m12) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (conn c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p12_14)) (reg10 _ _ ((prepare_read (by decide)).trans p12_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex12
  let m13 := advanceRegister c.base 12 m12 .x14 (c.a.connection)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x14 (c.a.connection) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have p13_14 : m13.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m13,m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok13 : c.access (c.a.connection+1520) 8 := ⟨rfl,(.inr (.connField 1520 (by decide) (by decide)))⟩
  have value13 : loadWord p m13 (c.a.connection+1520) = x := by
    rw [readView]
    simp only [m13,m12,m11,m10,kept_view,store_view e]
    exact val12
  let m14 := advanceRegister c.base 13 m13 .x13 (x)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.a.connection) (a:=c.a.connection+1520) (word:=x) e
    (.Regidx 14) (.Regidx 13) 1520 .x13 id rfl ok13 (e.readAligned _ _ ok13) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p13_14)) value13 put13 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.a.connection+1520,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x14).map fun a => (a+1520#64,8)) = _
    rw [p13_14]; rfl
  have fr11 : Same c p s m11 := Same.advance h.frame c.base 10 .x10 (c.a.state)
  have fr12 : Same c p s m12 := Same.advance fr11 c.base 11 .x14 (word (conn c.a.q))
  have fr13 : Same c p s m13 := Same.advance fr12 c.base 12 .x14 (c.a.connection)
  have fr14 : Same c p s m14 := Same.advance fr13 c.base 13 .x13 (x)
  have mem : view p m14 = (view p t) := by
    simp only [m14,m13,m12,m11,m10,kept_view,store_view e]
  have saved : Slots c s (view p m14) := by
    simp only [mem]
    exact h.saved
  refine ⟨m14,(r10 (r11 (r12 (r13 (.done _))))),⟨⟨l14.stable,fr14,saved⟩,l14.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m14,m13,m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.ConnTeardown.RISCV64
