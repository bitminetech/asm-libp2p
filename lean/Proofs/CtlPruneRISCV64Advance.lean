import Proofs.CtlPruneRISCV64Update
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {pos : Nat} {f : Fields}

structure Advanced (c : Call) (p : Mapping) (s t : Machine) (pos : Nat) (f : Fields) : Prop extends
    At c p s t (c.base+144) (pos+(answer c pos).next.toNat) f where
  fresh : Inputs c.a (view p t).read64 (view p t).read8
  reply : Reply c pos (view p t)
  old : t.regs.get? .x14 = some (c.a.cursor pos)
  field : t.regs.get? .x15 = some ((answer c pos).key >>> 3)
  wire : t.regs.get? .x16 = some ((answer c pos).key &&& 7)
  value : t.regs.get? .x17 = some ((answer c pos).value)

theorem advance (e : Boundary c p s) (h : Checked c p s t pos f)
    (found : (answer c pos).found = 1)
    (bound : pos+(answer c pos).next.toNat ≤ c.a.q.input.length) :
    ∃ u, Segment c.base c.caller t (advanceEvents c) u ∧ Advanced c p s u pos f := by
  have pc := h.ipAt
  rw [if_pos found] at pc
  have item1 : c.localWord (c.frame+40) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let a1 := (view p t).write64 (c.frame+40) (c.a.cursor pos + (answer c pos).next)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view p t) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  have reply1 : Reply c pos a1 := Reply.temp e h.reply item1 (low40 c) _
  have item2 : c.localWord (c.frame+48) := (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  let a2 := a1.write64 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)
  have still2 : Inputs c.a a2.read64 a2.read8 :=
    (show Untouched c.a a1 a2 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)).inputs e.geometry still1
  have reply2 : Reply c pos a2 := Reply.temp e reply1 item2 (low48 c) _
  let m26 := t
  have l26 : Live c p s m26 26 := ⟨h.stable,loaded e h.frame,pc⟩
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok26 : c.access (c.frame+40) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value26 : loadWord p m26 (c.frame+40) = c.a.cursor pos := by
    rw [readView]; exact h.saved.cursor
  let m27 := advanceRegister c.base 26 m26 .x14 (c.a.cursor pos)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.cursor pos) e
    (.Regidx 2) (.Regidx 14) 40 .x14 id rfl ok26 (e.readAligned _ _ ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) value26 put14 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+40,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p26_2]; rfl
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok27 : c.access (c.frame+48) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
  have value27 : loadWord p m27 (c.frame+48) = word (c.a.q.input.length-pos) := by
    rw [readView]; exact h.saved.left
  let m28 := advanceRegister c.base 27 m27 .x15 (word (c.a.q.input.length-pos))
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+48) (word:=word (c.a.q.input.length-pos)) e
    (.Regidx 2) (.Regidx 15) 48 .x15 id rfl ok27 (e.readAligned _ _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) value27 put15 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+48,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p27_2]; rfl
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok28 : c.access (c.frame+120) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))))⟩)
  have value28 : loadWord p m28 (c.frame+120) = (answer c pos).next := by
    rw [readView]; exact h.reply.step
  let m29 := advanceRegister c.base 28 m28 .x16 ((answer c pos).next)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+120) (word:=(answer c pos).next) e
    (.Regidx 2) (.Regidx 16) 120 .x16 id rfl ok28 (e.readAligned _ _ ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) value28 put16 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+120,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p28_2]; rfl
  have p29_14 : m29.regs.get? .x14 = some (c.a.cursor pos) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p29_16 : m29.regs.get? .x16 = some ((answer c pos).next) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex29 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 29 m29) _ (.Regidx 14) (.Regidx 16) (.Regidx 17) .ADD (c.a.cursor pos) ((answer c pos).next)
    (reg14 _ _ ((prepare_read (by decide)).trans p29_14)) (reg16 _ _ ((prepare_read (by decide)).trans p29_16)) (put17 _ _)
  let m30 := advanceRegister c.base 29 m29 .x17 (c.a.cursor pos + (answer c pos).next)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x17 (c.a.cursor pos + (answer c pos).next) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_2 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p30_17 : m30.regs.get? .x17 = some (c.a.cursor pos + (answer c pos).next) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok30 : c.writable (c.frame+40) := (.inl item1)
  let m31 := storeAdvanced p c.base 30 m30 (c.frame+40) (c.a.cursor pos + (answer c pos).next)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.cursor pos + (answer c pos).next) e
    (.Regidx 17) (.Regidx 2) 40 rfl ok30 (e.writeAligned _ ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p30_2)) (reg17 _ _ ((prepare_read (by decide)).trans p30_17)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+40,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p30_2]; rfl
  have p31_15 : m31.regs.get? .x15 = some (word (c.a.q.input.length-pos)) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p31_16 : m31.regs.get? .x16 = some ((answer c pos).next) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex31 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 31 m31) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .SUB (word (c.a.q.input.length-pos)) ((answer c pos).next)
    (reg15 _ _ ((prepare_read (by decide)).trans p31_15)) (reg16 _ _ ((prepare_read (by decide)).trans p31_16)) (put15 _ _)
  let m32 := advanceRegister c.base 31 m31 .x15 (word (c.a.q.input.length-pos) - (answer c pos).next)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x15 (word (c.a.q.input.length-pos) - (answer c pos).next) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p32_15 : m32.regs.get? .x15 = some (word (c.a.q.input.length-pos) - (answer c pos).next) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok32 : c.writable (c.frame+48) := (.inl item2)
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=c.frame) (a:=c.frame+48) (word:=word (c.a.q.input.length-pos) - (answer c pos).next) e
    (.Regidx 15) (.Regidx 2) 48 rfl ok32 (e.writeAligned _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) (reg15 _ _ ((prepare_read (by decide)).trans p32_15)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+48,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p32_2]; rfl
  have eq : view p m33 = a2 := by
    simp only [m33,m32,m31,m30,m29,m28,m27,m26,store_view e,kept_view]
    rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok33 : c.access (c.frame+88) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))⟩)
  have value33 : loadWord p m33 (c.frame+88) = (answer c pos).key >>> 3 := by
    rw [readView]; rw [show view p m33 = a2 from eq]; exact reply2.field
  let m34 := advanceRegister c.base 33 m33 .x15 ((answer c pos).key >>> 3)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.frame) (a:=c.frame+88) (word:=(answer c pos).key >>> 3) e
    (.Regidx 2) (.Regidx 15) 88 .x15 id rfl ok33 (e.readAligned _ _ ok33) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) value33 put15 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+88,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p33_2]; rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok34 : c.access (c.frame+96) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))⟩)
  have value34 : loadWord p m34 (c.frame+96) = (answer c pos).key &&& 7 := by
    rw [readView]; rw [show view p m34 = a2 from eq]; exact reply2.wire
  let m35 := advanceRegister c.base 34 m34 .x16 ((answer c pos).key &&& 7)
  obtain ⟨h34,l35⟩ := l34.load (j:=35) (ptr:=c.frame) (a:=c.frame+96) (word:=(answer c pos).key &&& 7) e
    (.Regidx 2) (.Regidx 16) 96 .x16 id rfl ok34 (e.readAligned _ _ ok34) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) value34 put16 rfl (by decide) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+96,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p34_2]; rfl
  have p35_2 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok35 : c.access (c.frame+104) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))⟩)
  have value35 : loadWord p m35 (c.frame+104) = (answer c pos).value := by
    rw [readView]; rw [show view p m35 = a2 from eq]; exact reply2.value
  let m36 := advanceRegister c.base 35 m35 .x17 ((answer c pos).value)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.frame) (a:=c.frame+104) (word:=(answer c pos).value) e
    (.Regidx 2) (.Regidx 17) 104 .x17 id rfl ok35 (e.readAligned _ _ ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p35_2)) value35 put17 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+104,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p35_2]; rfl
  have f31 : Same c p s m31 := store_frame (t:=m30) (b:=c.base) (i:=30) (v:=c.a.cursor pos + (answer c pos).next) e h.frame ok30
  have f33 : Same c p s m33 := store_frame (t:=m32) (b:=c.base) (i:=32) (v:=word (c.a.q.input.length-pos) - (answer c pos).next) e f31 ok32
  have endView : view p m36 = a2 := eq
  refine ⟨m36,?_,⟨⟨⟨l36.stable,f33,by rw [endView]; exact h.saved.moveWords e bound⟩,l36.pc,?_⟩,
    by rw [endView]; exact still2,by rw [endView]; exact reply2,?_,?_,?_,?_⟩⟩
  · exact (r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (.done _)))))))))))
  all_goals simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

end Libp2p.CtlPrune.RISCV64
