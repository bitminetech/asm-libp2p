import Proofs.CtlPruneRISCV64Search
import Proofs.CtlPruneRemoval
import Proofs.MeshRemoveRISCV64Equal
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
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
variable {pos i : Nat}

structure Selected (c : Call) (p : Mapping) (s t : Machine) (pos i : Nat) : Prop extends
    At c p s t (if joined (c.a.q.row i) then c.base+348 else c.base+364)
      pos (fields c.a.q) (c.a.cell i) where
  fresh : Inputs c.a (view p t).read64 (view p t).read8
  cell : t.regs.get? .x10 = some (c.a.cell i)
  topic : t.regs.get? .x11 = some (c.a.topic i)

structure Waiting (c : Call) (p : Mapping) (s t : Machine) (pos i : Nat) : Prop extends
    At c p s t (c.base+364) pos (fields c.a.q) (c.a.cell i) where
  data : Staged .riscv64 c.a (view p t)

structure Removing (c : Call) (p : Mapping) (s t : Machine) (pos i : Nat) : Prop extends
    Held c p s t pos (fields c.a.q) (c.a.cell i) where
  pc : t.regs.get? .PC = some c.remove
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some (c.base+364)
  cell : t.regs.get? .x10 = some (c.a.cell i)
  topic : t.regs.get? .x11 = some (c.a.topic i)
  clock : t.regs.get? .x12 = some (c.a.request+32)
  scoring : t.regs.get? .x13 = some (c.a.request+40)
  fresh : Inputs c.a (view p t).read64 (view p t).read8

theorem bypass (h : Selected c p s t pos i) (found : CtlPrune.target c.a.q = some i)
    (skip : ¬joined (c.a.q.row i)) : Waiting c p s t pos i := by
  have here := h.toAt
  rw [if_neg skip] at here
  exact ⟨here,noRemoval h.fresh found skip⟩

theorem selectRow (e : Boundary c p s) (h : LocatedRow c p s t pos (some i))
    (found : CtlPrune.target c.a.q = some i) :
    ∃ u, Segment c.base c.caller t (selectEvents c i) u ∧ Selected c p s u pos i := by
  have hi := targetBound _ found
  obtain ⟨cell,topic⟩ := h.placed i rfl
  have pc : t.regs.get? .PC = some (c.base+332) := h.ipAt
  have item1 : c.localWord (c.frame+32) := (.inr (.inr (.inr (.inl rfl))))
  let a1 := (view p t).write64 (c.frame+32) (c.a.cell i)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view p t) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  let m83 := t
  have l83 : Live c p s m83 83 := ⟨h.stable,loaded e h.frame,pc⟩
  have p83_2 : m83.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell]
  have p83_10 : m83.regs.get? .x10 = some (c.a.cell i) := by
    simp (disch := decide) only [m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell]
  have ok83 : c.writable (c.frame+32) := (.inl item1)
  let m84 := storeAdvanced p c.base 83 m83 (c.frame+32) (c.a.cell i)
  obtain ⟨h83,l84⟩ := l83.store (j:=84) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cell i) e
    (.Regidx 10) (.Regidx 2) 32 rfl ok83 (e.writeAligned _ ok83) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p83_2)) (reg10 _ _ ((prepare_read (by decide)).trans p83_10)) rfl
  have r83 : Recorded c (event c.base 83 (some (c.frame+32,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p83_2]; rfl
  have eq : view p m84 = a1 := store_view e _ _ _ _ _
  have p84_10 : m84.regs.get? .x10 = some (c.a.cell i) := by
    simp (disch := decide) only [m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell]
  have ok84 : c.access (c.a.cell i) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inr (.inr (.inl rfl)))⟩))))))⟩)
  have value84 : loadWord p m84 (c.a.cell i) = (c.a.q.row i).mesh.departure.member := by
    rw [readView,eq];exact (still1.records i hi).fields.member
  let m85 := advanceRegister c.base 84 m84 .x14 ((c.a.q.row i).mesh.departure.member)
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.a.cell i) (a:=c.a.cell i) (word:=(c.a.q.row i).mesh.departure.member) e
    (.Regidx 10) (.Regidx 14) 0 .x14 id rfl ok84 (e.readAligned _ _ ok84) (by change c.a.cell i + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p84_10)) value84 put14 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.a.cell i,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p84_10]; simp
  have p85_14 : m85.regs.get? .x14 = some ((c.a.q.row i).mesh.departure.member) := by
    simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cell]
  have ex85 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 85 m85) _ (.Regidx 14) (.Regidx 14) .ANDI ((c.a.q.row i).mesh.departure.member) 2
    (reg14 _ _ ((prepare_read (by decide)).trans p85_14)) (put14 _ _)
  let m86 := advanceRegister c.base 85 m85 .x14 ((c.a.q.row i).mesh.departure.member &&& 2)
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x14 ((c.a.q.row i).mesh.departure.member &&& 2) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have frame : Same c p s m84 := store_frame (t:=t) (b:=c.base) (i:=83) (v:=c.a.cell i) e h.frame ok83
  have bits : m86.regs.get? .x14 = some ((c.a.q.row i).mesh.departure.member &&& 2) :=
    advance_known _ _ _ _ _ (by decide)
  have run := (stepBranch (j:=91) (k:=87) e l86 20 (.Regidx 14) (.Regidx 0)
    .BEQ ((c.a.q.row i).mesh.departure.member &&& 2) 0 rfl rfl rfl
    (reg14 _ _ ((prepare_read (by decide)).trans bits)) rfl).1
  have saved : Slots c s (view p m84) pos (fields c.a.q) (c.a.cell i) := by
    rw [eq]; exact h.saved.selectWords e i
  have fresh : Inputs c.a (view p m84).read64 (view p m84).read8 := by
    rw [eq];exact still1
  by_cases active : joined (c.a.q.row i)
  · have zero : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.row i).mesh.departure.member &&& 2) 0 = false :=
      beq_eq_false_iff_ne.mpr active
    rw [zero] at run
    obtain ⟨edge,live⟩ := l86.fall (j:=87) e rfl run
    refine ⟨_,r83 (r84 (r85 (edge.recorded (data:=none) rfl (.done _)))),
      ⟨⟨⟨live.stable,frame,saved⟩,?_,?_⟩,fresh,?_,?_⟩⟩
    · rw [if_pos active];exact live.pc
    all_goals simp (disch := decide) only [proceeded,redirected,m86,m85,m84,m83,store_other,advance_other,h.stack,cell,topic]
  · have zero : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.row i).mesh.departure.member &&& 2) 0 = true :=
      beq_iff_eq.mpr (Classical.byContradiction active)
    rw [zero] at run
    obtain ⟨edge,live⟩ := l86.taken (j:=91) e run
    refine ⟨_,r83 (r84 (r85 (edge.recorded (data:=none) rfl (.done _)))),
      ⟨⟨⟨live.stable,frame,saved⟩,?_,?_⟩,fresh,?_,?_⟩⟩
    · rw [if_neg active];exact live.pc
    all_goals simp (disch := decide) only [proceeded,redirected,m86,m85,m84,m83,store_other,advance_other,h.stack,cell,topic]

end Libp2p.CtlPrune.RISCV64
