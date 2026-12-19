import Proofs.FanoutListRISCV64Select
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure MarkAt (c : Call) (p : Mapping) (s t : Machine) (j : Nat) : Prop extends At c p s t (c.base+152) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  stride : t.regs.get? .x14 = some (word (c.a.q.stride))
  stop : t.regs.get? .x15 = some (word (limit c.a.q))
  index : t.regs.get? .x5 = some (word (j))
  data : Marked c.a j (view p t).read64 (view p t).read32

theorem resume (e : Boundary c p s) (h : Selected c p s t) :
    ∃ u, Segment c.base c.caller t (resumeEvents c) u ∧ MarkAt c p s u 0 := by
  have w : c.a.edit (c.a.topic+296) := .inr (.inl rfl)
  have ok : c.writable (c.a.topic+296) := .inr w
  have mark := h.drawn.mark e.geometry
  have stride := mark.2.2.2.2.2.1
  let m35 := t
  have l35 : Live c p s m35 35 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p35_14 : m35.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m35,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have p35_15 : m35.regs.get? .x15 = some (word (limit c.a.q)) := by
    simp (disch := decide) only [m35,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have ok35 : c.writable (c.a.topic+296) := ok
  let m36 := storeAdvanced p c.base 35 m35 (c.a.topic+296) (word (limit c.a.q))
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (ptr:=c.a.topic) (a:=c.a.topic+296) (word:=word (limit c.a.q)) e
    (.Regidx 15) (.Regidx 14) 296 rfl ok35 (e.writeAligned _ ok35) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p35_14)) (reg15 _ _ ((prepare_read (by decide)).trans p35_15)) rfl
  have r35 : Recorded c (event c.base 35 (some (c.a.topic+296,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x14).map fun a => (a+296#64,8)) = _
    rw [p35_14]; rfl
  have p36_12 : m36.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have ok36 : c.access (c.a.transfer+8) 8 := (.inl ⟨rfl,.inr (.inl (.inr (.inl rfl)))⟩)
  have value36 : loadWord p m36 (c.a.transfer+8) = word c.a.q.stride := by
    rw [readView]; unfold m36; rw [store_view e]; exact stride
  let m37 := advanceRegister c.base 36 m36 .x14 (word c.a.q.stride)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.a.transfer) (a:=c.a.transfer+8) (word:=word c.a.q.stride) e
    (.Regidx 12) (.Regidx 14) 8 .x14 id rfl ok36 (e.readAligned _ _ ok36) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p36_12)) value36 put14 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.a.transfer+8,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x12).map fun a => (a+8#64,8)) = _
    rw [p36_12]; rfl
  have ex37 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 37 m37) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 0
    rfl (put5 _ _)
  have same37 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same37] at ex37
  let m38 := advanceRegister c.base 37 m37 .x5 (0)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x5 (0) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have frame : Same c p s m38 := h.frame.store e ok (word (limit c.a.q))
  have mem : view p m38 = (view p t).write64 (c.a.topic+296) (word (limit c.a.q)) := store_view e _ _ _ _ _
  refine ⟨m38,(r35 (r36 (r37 (.done _)))),⟨⟨⟨l38.stable,frame,by rw [mem];exact h.saved.edit e w _⟩,l38.pc,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact mark⟩⟩
  all_goals simp (disch := decide) only [m38,m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack,id] <;> rfl

theorem startMark (e : Boundary c p s) (h : DrawAt c p s t) (d : Collected c.a (view p t))
    (empty : c.a.q.previous = 0) :
    ∃ u v, DrawRun c t u ∧ Segment c.base c.caller u (drawEvents c) v ∧ MarkAt c p s v 0 := by
  obtain ⟨u,run,atU,data,len⟩ := invokeDraw e h d empty
  obtain ⟨w,first,sel⟩ := selectLimit e atU data len
  obtain ⟨v,last,mark⟩ := resume e sel
  exact ⟨u,v,run,first.append last,mark⟩

end Libp2p.FanoutList.RISCV64
