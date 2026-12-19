import Proofs.OnUnsubscribeRISCV64Enter
import Proofs.OnUnsubscribeHistory
import Proofs.OnUnsubscribeRISCV64Select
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

structure Flagged (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends At  c p s t (c.base+136) where
  header : Header c.a (view p t)
  prior : begun c.a (view p s) i (project c.a (view p t))
  cell : t.regs.get? .x10 = some (word i)
  topic : t.regs.get? .x11 = some (c.a.topic i)

theorem Slots.same (h : Slots c s m)
    (same : ∀ x, c.localWord x → n.read64 x = m.read64 x) : Slots c s n :=
  ⟨(same _ (.inl rfl)).trans h.link,
   (same _ (.inr (.inl rfl))).trans h.state,
   (same _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))).trans h.now⟩

theorem savedData (e : Boundary c p s) (h : Slots c s m)
    (w : ∀ y, covers x 8 y → c.a.writes y) : Slots c s (m.write64 x v) := by
  apply h.same
  intro y k
  exact (keepStore _ _ (fun z hx hy =>
    e.stackApart z (e.slot _ k z hy) (Args.writesData (w z hx)))).whole

theorem mark (e : Boundary c p s) (h : Selected c p s t i) (found : active c.a.q i) :
    ∃ u, Segment c.base c.caller t (flagEvents c i) u ∧ Flagged c p s u i := by
  have data : ∃ j, active c.a.q j ∧ (c.a.topic i+8 = c.a.topic j+8 ∨ c.a.topic i+8 = c.a.topic j) :=
    ⟨i,found,.inl rfl⟩
  let a := (view p t).write64 (c.a.topic i+8) (cleared (c.a.q.topic i))
  have prior : begun c.a (view p s) i (project c.a a) := ⟨_,h.untouched.projectEq,rfl⟩
  have saved : Slots c s a := savedData e h.saved (fun _ => Args.edit e.geometry data)
  have header := setFlag e.geometry found h.fresh
  let m32 := t
  have l32 : Live c p s m32 32 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p32_17 : m32.regs.get? .x17 = some ((c.a.q.topic i).flags) := by
    simp (disch := decide) only [m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.flags]
  have ex32 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 32 m32) _ (.Regidx 17) (.Regidx 17) .ANDI ((c.a.q.topic i).flags) 4082
    (reg17 _ _ ((prepare_read (by decide)).trans p32_17)) (put17 _ _)
  let m33 := advanceRegister c.base 32 m32 .x17 (cleared (c.a.q.topic i))
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x17 (cleared (c.a.q.topic i)) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have p33_11 : m33.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m33,m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.flags]
  have p33_17 : m33.regs.get? .x17 = some (cleared (c.a.q.topic i)) := by
    simp (disch := decide) only [m33,m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.flags]
  have ok33 : c.writable (c.a.topic i+8) := (.inr data)
  let m34 := storeAdvanced p c.base 33 m33 (c.a.topic i+8) (cleared (c.a.q.topic i))
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (ptr:=c.a.topic i) (a:=c.a.topic i+8) (word:=cleared (c.a.q.topic i)) e
    (.Regidx 17) (.Regidx 11) 8 rfl ok33 (e.writeAligned _ ok33) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p33_11)) (reg17 _ _ ((prepare_read (by decide)).trans p33_17)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.a.topic i+8,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p33_11]; rfl
  have fr : Same c p s m34 := store_frame (t:=m33) (b:=c.base) (i:=33) e h.frame ok33
  have eq : view p m34 = a := store_view e _ _ _ _ _
  refine ⟨m34,(r32 (r33 (.done _))),⟨⟨⟨l34.stable,fr,by rw [eq];exact saved⟩,l34.pc,?_⟩,
    by rw [eq];exact header,by rw [eq];exact prior,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m34,m33,m32,advance_other,store_other,h.stack,h.cell,h.topic]

end Libp2p.OnUnsubscribe.RISCV64
