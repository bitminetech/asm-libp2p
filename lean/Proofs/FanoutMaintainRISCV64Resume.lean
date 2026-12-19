import Proofs.FanoutMaintainRISCV64Select
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure MarkAt (c : Call) (p : Mapping) (s t : Machine) (j : Nat) : Prop extends At c p s t (c.base+356) where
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
  have stride := (keepStore (view p t) (sizeAfter c.a.q)
    (e.geometry.transferTopic.flip.left (i := 296) (k := 8) (by decide))).part (i := 8) (k := 8) (by decide)
  have stride := stride.whole.trans h.drawn.stride
  let m84 := t
  have l84 : Live c p s m84 84 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p84_14 : m84.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m84,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have ok84 : c.access (c.a.topic+296) 8 := (.inl ⟨rfl,.inr (.inr (.inl rfl))⟩)
  have value84 : loadWord p m84 (c.a.topic+296) = word (retained c.a.q).length := by
    rw [readView]; exact h.drawn.size
  let m85 := advanceRegister c.base 84 m84 .x5 (word (retained c.a.q).length)
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.a.topic) (a:=c.a.topic+296) (word:=word (retained c.a.q).length) e
    (.Regidx 14) (.Regidx 5) 296 .x5 id rfl ok84 (e.readAligned _ _ ok84) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p84_14)) value84 put5 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.a.topic+296,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x14).map fun a => (a+296#64,8)) = _
    rw [p84_14]; rfl
  have p85_5 : m85.regs.get? .x5 = some (word (retained c.a.q).length) := by
    simp (disch := decide) only [m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have p85_15 : m85.regs.get? .x15 = some (word (limit c.a.q)) := by
    simp (disch := decide) only [m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have ex85 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 85 m85) _ (.Regidx 5) (.Regidx 15) (.Regidx 5) .ADD (word (retained c.a.q).length) (word (limit c.a.q))
    (reg5 _ _ ((prepare_read (by decide)).trans p85_5)) (reg15 _ _ ((prepare_read (by decide)).trans p85_15)) (put5 _ _)
  let m86 := advanceRegister c.base 85 m85 .x5 (sizeAfter c.a.q)
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x5 (sizeAfter c.a.q) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have p86_14 : m86.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m86,m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have p86_5 : m86.regs.get? .x5 = some (sizeAfter c.a.q) := by
    simp (disch := decide) only [m86,m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have ok86 : c.writable (c.a.topic+296) := ok
  let m87 := storeAdvanced p c.base 86 m86 (c.a.topic+296) (sizeAfter c.a.q)
  obtain ⟨h86,l87⟩ := l86.store (j:=87) (ptr:=c.a.topic) (a:=c.a.topic+296) (word:=sizeAfter c.a.q) e
    (.Regidx 5) (.Regidx 14) 296 rfl ok86 (e.writeAligned _ ok86) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p86_14)) (reg5 _ _ ((prepare_read (by decide)).trans p86_5)) rfl
  have r86 : Recorded c (event c.base 86 (some (c.a.topic+296,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x14).map fun a => (a+296#64,8)) = _
    rw [p86_14]; rfl
  have p87_12 : m87.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m87,m86,m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack]
  have ok87 : c.access (c.a.transfer+8) 8 := (.inl ⟨rfl,.inr (.inl (.inr (.inl rfl)))⟩)
  have value87 : loadWord p m87 (c.a.transfer+8) = word c.a.q.stride := by
    rw [readView]; unfold m87; rw [store_view e]; exact stride
  let m88 := advanceRegister c.base 87 m87 .x14 (word c.a.q.stride)
  obtain ⟨h87,l88⟩ := l87.load (j:=88) (ptr:=c.a.transfer) (a:=c.a.transfer+8) (word:=word c.a.q.stride) e
    (.Regidx 12) (.Regidx 14) 8 .x14 id rfl ok87 (e.readAligned _ _ ok87) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p87_12)) value87 put14 rfl (by decide) rfl
  have r87 : Recorded c (event c.base 87 (some (c.a.transfer+8,8))) m87 m88 := by
    apply h87.recorded
    change event c.base 87 ((m87.regs.get? .x12).map fun a => (a+8#64,8)) = _
    rw [p87_12]; rfl
  have ex88 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 88 m88) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 0
    rfl (put5 _ _)
  have same88 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same88] at ex88
  let m89 := advanceRegister c.base 88 m88 .x5 (0)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x5 (0) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have frame : Same c p s m89 := h.frame.store e ok (sizeAfter c.a.q)
  have mem : view p m89 = (view p t).write64 (c.a.topic+296) (sizeAfter c.a.q) := store_view e _ _ _ _ _
  refine ⟨m89,(r84 (r85 (r86 (r87 (r88 (.done _)))))),⟨⟨⟨l89.stable,frame,by rw [mem];exact h.saved.edit e w _⟩,l89.pc,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact mark⟩⟩
  all_goals simp (disch := decide) only [m89,m88,m87,m86,m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.topic,h.limit,h.transfer,h.list,h.peers,h.column,h.stack,id] <;> rfl

theorem startMark (e : Boundary c p s) (h : DrawAt c p s t) (d : Collected c.a (view p t))
    (empty : (retained c.a.q).length < goal c.a.q) :
    ∃ u v, DrawRun c t u ∧ Segment c.base c.caller u (drawEvents c) v ∧ MarkAt c p s v 0 := by
  obtain ⟨u,run,atU,data,len⟩ := invokeDraw e h d empty
  obtain ⟨w,first,sel⟩ := selectLimit e atU data len
  obtain ⟨v,last,mark⟩ := resume e sel
  exact ⟨u,v,run,first.append last,mark⟩

end Libp2p.FanoutMaintain.RISCV64
