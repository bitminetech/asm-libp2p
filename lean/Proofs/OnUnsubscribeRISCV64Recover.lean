import Proofs.OnUnsubscribeRISCV64Removing
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem recover (e : Boundary c p s) (h : RemoveDone c p s t i j) :
    ∃ u, Segment c.base c.caller t (recoverEvents c) u ∧ Skipping c p s u i j := by
  have rack : Ready c (view p t) i :=
    ⟨h.rack.place,h.rack.which,h.rack.offset,h.rack.first,h.rack.total,h.rack.stride,h.rack.time,h.rack.duration⟩
  let m83 := t
  have l83 : Live c p s m83 83 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p83_2 : m83.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m83,advance_known,advance_other,store_other,redirected,proceeded,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok83 : c.access (c.frame+32) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value83 : loadWord p m83 (c.frame+32) = c.a.cell i j := by
    rw [readView];exact h.rack.cellPos
  let m84 := advanceRegister c.base 83 m83 .x10 (c.a.cell i j)
  obtain ⟨h83,l84⟩ := l83.load (j:=84) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cell i j) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok83 (e.readAligned _ _ ok83) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p83_2)) value83 put10 rfl (by decide) rfl
  have r83 : Recorded c (event c.base 83 (some (c.frame+32,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p83_2]; rfl
  have p84_2 : m84.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m84,advance_known,advance_other,store_other,redirected,proceeded,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok84 : c.access (c.frame+48) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
  have value84 : loadWord p m84 (c.frame+48) = word (c.a.q.peers - j) := by
    rw [readView];exact h.rack.remaining
  let m85 := advanceRegister c.base 84 m84 .x15 (word (c.a.q.peers - j))
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.frame) (a:=c.frame+48) (word:=word (c.a.q.peers - j)) e
    (.Regidx 2) (.Regidx 15) 48 .x15 id rfl ok84 (e.readAligned _ _ ok84) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p84_2)) value84 put15 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.frame+48,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p84_2]; rfl
  have p85_2 : m85.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m85,advance_known,advance_other,store_other,redirected,proceeded,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok85 : c.access (c.frame+80) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩)
  have value85 : loadWord p m85 (c.frame+80) = word j := by
    rw [readView];exact h.rack.peer
  let m86 := advanceRegister c.base 85 m85 .x13 (word j)
  obtain ⟨h85,l86⟩ := l85.load (j:=86) (ptr:=c.frame) (a:=c.frame+80) (word:=word j) e
    (.Regidx 2) (.Regidx 13) 80 .x13 id rfl ok85 (e.readAligned _ _ ok85) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p85_2)) value85 put13 rfl (by decide) rfl
  have r85 : Recorded c (event c.base 85 (some (c.frame+80,8))) m85 m86 := by
    apply h85.recorded
    change event c.base 85 ((m85.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p85_2]; rfl
  refine ⟨m86,?_,⟨⟨⟨⟨l86.stable,h.frame,h.saved⟩,l86.pc,?_⟩,rack,?_,?_,?_⟩,h.prior⟩⟩
  · exact (r83 (r84 (r85 (.done _))))
  all_goals simp (disch := decide) only [m86,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id]

end Libp2p.OnUnsubscribe.RISCV64
