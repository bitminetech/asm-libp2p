import Proofs.ConnOutRISCV64Ms

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem readFrame (e : Boundary c p s) (k : Nat) (hk : k+8 ≤ 32) :
    mappedBytes (p.view (stage c p s)) (address c.frameBase k) 8 =
    mappedBytes (p.view (saved c p s)) (address c.frameBase k) 8 := by
  apply mapped_equal
  intro j hj
  refine Delta.inside e (stageDelta e) (fun _ a => .inl (stageInside e a))
    (.inl (frameWord e k (by omega) j hj)) ?_
  change ¬ SeenFind.AtByte _ 144 (address (address c.frameBase k) j)
  rw [addr_add]
  exact addrApart (k := 32) (by decide) (by omega) (by omega)

theorem savedConn (e : Boundary c p s) :
    mappedBytes (p.view (stage c p s)) (c.frameBase+16) 8 = c.conn :=
  (readFrame e 16 (by decide)).trans (mapped_saved_word p (spills c p s) _ _
    (e.contiguous _ (.inr (.inl rfl))))

theorem sameMem (p : Mapping) (eq : t.mem = u.mem) (a : Address) (n : Nat) :
    mappedBytes (p.view t) a n = mappedBytes (p.view u) a n := by
  apply mapped_equal
  intro i _
  simp only [Placement.view,eq]

structure NoiseArgs (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  mem : t.mem = (stage c p s).mem
  pc : t.regs.get? .PC = some c.noise.base
  sp : t.regs.get? .x2 = some c.frameBase
  ret : t.regs.get? .x1 = some (c.base+40)
  conn : t.regs.get? .x10 = some c.conn
  input : t.regs.get? .x11 = some c.buf
  output : t.regs.get? .x12 = some (c.frameBase+24)

theorem betweenCalls (e : Boundary c p s) (h : Framed c p s t) :
    ∃ u, Segment c.base c.caller t (between c) u ∧ NoiseArgs c p s u := by
  let t6 := t
  have l6 : Live c p s t6 6 := h.live
  have r6_2 : t6.regs.get? .x2 = some c.frameBase := h.sp
  let t7 := advanceRegister c.base 6 t6 .x10 (c.conn)
  obtain ⟨h6,l7⟩ := l6.load (j := 7) (word := c.conn) (ptr := c.frameBase) (a := (c.frameBase+16)) e
    (.Regidx 2) (.Regidx 10) 16 .x10 (fun v => v) rfl (.stack 16 (.inr (.inl rfl)))
    (aligned e 16 (by decide)) rfl (read_x2 _ _ ((prepare_read (by decide)).trans r6_2))
    ((sameMem p h.mem _ _).trans (savedConn e)) put10 rfl (by decide) rfl
  have edge6 : Recorded c (event c.base 6 (some ((c.frameBase+16),8))) t6 t7 := by
    apply h6.recorded
    change event c.base 6 ((t6.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [r6_2]; rfl
  have r7_10 : t7.regs.get? .x10 = some (c.conn) := advance_known _ _ _ _ _ (by decide)
  have r7_2 : t7.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r6_2
  let t8 := advanceRegister c.base 7 t7 .x11 (c.buf)
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 t7) _ (.Regidx 2) (.Regidx 11) 32#12 (c.frameBase)
    (read_x2 _ _ ((prepare_read (by decide)).trans r7_2)) (put11 _ _)
  have sum7 : (c.frameBase) + sign_extend (m := 64) (32#12) = (c.buf) := rfl
  rw [sum7] at ex7
  obtain ⟨h7,l8⟩ := l7.writeReg (j := 8) e .x11 (c.buf) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  have r8_11 : t8.regs.get? .x11 = some (c.buf) := advance_known _ _ _ _ _ (by decide)
  have r8_2 : t8.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7_2
  let t9 := advanceRegister c.base 8 t8 .x12 (c.frameBase+24)
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 t8) _ (.Regidx 2) (.Regidx 12) 24#12 (c.frameBase)
    (read_x2 _ _ ((prepare_read (by decide)).trans r8_2)) (put12 _ _)
  have sum8 : (c.frameBase) + sign_extend (m := 64) (24#12) = (c.frameBase+24) := rfl
  rw [sum8] at ex8
  obtain ⟨h8,l9⟩ := l8.writeReg (j := 9) e .x12 (c.frameBase+24) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have r9_12 : t9.regs.get? .x12 = some (c.frameBase+24) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨h9,st⟩ := transfer9 e l9
  have edge9 : Recorded c (event c.base 9) t9 (enter c.base c.noise.base 9 t9) := h9.recorded rfl
  refine ⟨_,edge6 (edge7 (edge8 (edge9 (.done _)))),⟨st,h.mem,read_put _ _ _,?_,?_,?_,?_,?_⟩⟩
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r8_2)
  · rw [enter,read_put_other _ _ _ _ (by decide),read_put,linkAddress9]
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7_10))
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r8_11)
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans r9_12

end Libp2p.ConnOut.RISCV64
