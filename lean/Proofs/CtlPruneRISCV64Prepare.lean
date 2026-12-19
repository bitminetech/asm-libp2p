import Proofs.CtlPruneRISCV64Enter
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

structure Ready (c : Call) (p : Mapping) (s t : Machine) (pos : Nat) (f : Fields) : Prop extends Held c p s t pos f where
  pc : t.regs.get? .PC = some c.decoder
  sp : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some (c.base+92)
  src : t.regs.get? .x10 = some (c.a.chunk pos)
  io : t.regs.get? .x11 = some c.io
  fresh : Inputs c.a (view p t).read64 (view p t).read8
  offset : (view p t).read64 c.io = word (next c.a.q pos).offset
  length : (view p t).read64 (c.io+8) = word (c.a.q.input.length-pos)

theorem prepareScan (e : Boundary c p s) (h : Cursor c p s t pos f) :
    ∃ u, Segment c.base c.caller t (prepareEvents c) u ∧ Ready c p s u pos f := by
  have item0 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have item1 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let a0 := (view p t).write64 (c.frame+80) (word (next c.a.q pos).offset)
  have kept0 : Slots c s a0 pos f :=
    Slots.temp (x:=c.frame+80) e h.saved item0 (temp80 c) _
  have still0 : Inputs c.a a0.read64 a0.read8 :=
    (show Untouched c.a (view p t) a0 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item0 _ hx) hy)).inputs e.geometry h.fresh
  let a1 := a0.write64 (c.frame+88) (word (c.a.q.input.length-pos))
  have kept1 : Slots c s a1 pos f :=
    Slots.temp (x:=c.frame+88) e kept0 item1 (temp88 c) _
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a a0 a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry still0
  have word0 : a1.read64 (c.frame+80) = word (next c.a.q pos).offset := by
    rw [show a1.read64 (c.frame+80) = a0.read64 (c.frame+80) from (keepStore _ _ (e.isolated _ item1 _ item0 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have word1 : a1.read64 (c.frame+88) = word (c.a.q.input.length-pos) := by
    exact RandomBlock.store_load _ _ _
  let m15 := t
  have l15 : Live c p s m15 15 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p15_2 : m15.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok15 : c.access (c.frame+40) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value15 : loadWord p m15 (c.frame+40) = c.a.cursor pos := by
    rw [readView]; exact h.saved.cursor
  let m16 := advanceRegister c.base 15 m15 .x14 (c.a.cursor pos)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.cursor pos) e
    (.Regidx 2) (.Regidx 14) 40 .x14 id rfl ok15 (e.readAligned _ _ ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p15_2)) value15 put14 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+40,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p15_2]; rfl
  have p16_2 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok16 : c.access (c.frame+48) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
  have value16 : loadWord p m16 (c.frame+48) = word (c.a.q.input.length-pos) := by
    rw [readView]; exact h.saved.left
  let m17 := advanceRegister c.base 16 m16 .x15 (word (c.a.q.input.length-pos))
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+48) (word:=word (c.a.q.input.length-pos)) e
    (.Regidx 2) (.Regidx 15) 48 .x15 id rfl ok16 (e.readAligned _ _ ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16_2)) value16 put15 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+48,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p16_2]; rfl
  have p17_14 : m17.regs.get? .x14 = some (c.a.cursor pos) := by
    simp (disch := decide) only [m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 14) (.Regidx 10) .ANDI (c.a.cursor pos) 4088
    (reg14 _ _ ((prepare_read (by decide)).trans p17_14)) (put10 _ _)
  let m18 := advanceRegister c.base 17 m17 .x10 (c.a.cursor pos &&& 0xfffffffffffffff8)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x10 (c.a.cursor pos &&& 0xfffffffffffffff8) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have p18_14 : m18.regs.get? .x14 = some (c.a.cursor pos) := by
    simp (disch := decide) only [m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex18 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 18 m18) _ (.Regidx 14) (.Regidx 16) .ANDI (c.a.cursor pos) 7
    (reg14 _ _ ((prepare_read (by decide)).trans p18_14)) (put16 _ _)
  let m19 := advanceRegister c.base 18 m18 .x16 (c.a.cursor pos &&& 7)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x16 (c.a.cursor pos &&& 7) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_2 : m19.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p19_16 : m19.regs.get? .x16 = some (c.a.cursor pos &&& 7) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok19 : c.writable (c.frame+80) := (.inl item0)
  let m20 := storeAdvanced p c.base 19 m19 (c.frame+80) (c.a.cursor pos &&& 7)
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (ptr:=c.frame) (a:=c.frame+80) (word:=c.a.cursor pos &&& 7) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok19 (e.writeAligned _ ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p19_2)) (reg16 _ _ ((prepare_read (by decide)).trans p19_16)) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+80,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p19_2]; rfl
  have p20_2 : m20.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p20_15 : m20.regs.get? .x15 = some (word (c.a.q.input.length-pos)) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok20 : c.writable (c.frame+88) := (.inl item1)
  let m21 := storeAdvanced p c.base 20 m20 (c.frame+88) (word (c.a.q.input.length-pos))
  obtain ⟨h20,l21⟩ := l20.store (j:=21) (ptr:=c.frame) (a:=c.frame+88) (word:=word (c.a.q.input.length-pos)) e
    (.Regidx 15) (.Regidx 2) 88 rfl ok20 (e.writeAligned _ ok20) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p20_2)) (reg15 _ _ ((prepare_read (by decide)).trans p20_15)) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+88,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p20_2]; rfl
  have p21_2 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex21 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 21 m21) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 80
    (read_x2 _ _ ((prepare_read (by decide)).trans p21_2)) (put11 _ _)
  let m22 := advanceRegister c.base 21 m21 .x11 (c.io)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x11 (c.io) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  obtain ⟨call,stable⟩ := transferScan e l22
  let u := enterScan c.base m22
  have r22 : Recorded c (event c.base 22) m22 u := call.recorded rfl
  have f20 : Same c p s m20 := store_frame (t:=m19) (b:=c.base) (i:=19) (v:=c.a.cursor pos &&& 7) e h.frame ok19
  have f21 : Same c p s m21 := store_frame (t:=m20) (b:=c.base) (i:=20) (v:=word (c.a.q.input.length-pos)) e f20 ok20
  have eq : view p u = a1 := by
    change view p m21 = _
    simp only [m21,m20,store_view e,cursorOffset e.geometry]
    rfl
  refine ⟨u,?_,⟨⟨stable,f21,by rw [eq]; exact kept1⟩,
    read_put _ _ _,?_,?_,?_,?_,by rw [eq]; exact still1,by rw [eq]; exact word0,?_⟩⟩
  · exact (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (.done _)))))))))
  · simp (disch := decide) only [u,enterScan_other,m22,m21,m20,m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · unfold u enterScan
    rw [read_put_other _ _ _ _ (by decide),read_put,linkScan]
  · simp (disch := decide) only [u,enterScan_other,m22,m21,m20,m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,cursorChunk e.geometry]
  · simp (disch := decide) only [u,enterScan_other,m22,m21,m20,m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · rw [eq,Call.io,BitVec.add_assoc]; exact word1

end Libp2p.CtlPrune.RISCV64
