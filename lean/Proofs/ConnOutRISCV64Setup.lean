import Proofs.ConnOutRISCV64Transfer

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


structure MsArgs (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  mem : t.mem = (saved c p s).mem
  pc : t.regs.get? .PC = some c.encoder
  sp : t.regs.get? .x2 = some c.frameBase
  ret : t.regs.get? .x1 = some (c.base+24)
  slice : t.regs.get? .x10 = some c.slice
  src : t.regs.get? .x11 = some c.src
  buf : t.regs.get? .x12 = some c.buf

theorem setup (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (initial c) t ∧ MsArgs c p s t := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-176#12) input
  have adjust : c.stack + (-176#12).signExtend 64 = c.frameBase := by
    rw [Call.frameBase,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let t1 := advanceRegister c.base 0 s .x2 c.frameBase
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frameBase rfl (by decide) rfl ex
  have edge0 : Recorded c (event c.base 0) s t1 := first.recorded rfl
  have sp1 : t1.regs.get? .x2 = some c.frameBase := advance_known _ _ _ _ _ (by decide)
  have val1 : t1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let t2 := storeAdvanced p c.base 1 t1 c.frameBase c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frameBase) (a := c.frameBase) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.frameBase,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have sp2 : t2.regs.get? .x2 = some c.frameBase :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp1

  have r2_10 : t2.regs.get? .x10 = some c.conn :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.connPtr)
  let t3 := storeAdvanced p c.base 2 t2 (c.frameBase+16) c.conn
  obtain ⟨h2,l3⟩ := l2.store (j := 3) (word := c.conn) (ptr := c.frameBase) (a := c.frameBase+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl (.inr (.inl rfl)) (aligned e 16 (by decide)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp2)) (reg10 _ _ ((prepare_read (by decide)).trans r2_10)) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.frameBase+16,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [sp2]; rfl
  have r3_12 : t3.regs.get? .x12 = some c.slice :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.slicePtr))
  have r3_11 : t3.regs.get? .x11 = some c.src :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.srcPtr))
  have r3_2 : t3.regs.get? .x2 = some (c.frameBase) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp2
  let t4 := advanceRegister c.base 3 t3 .x10 (c.slice)
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 3 t3) _ (.Regidx 12) (.Regidx 10) 0#12 (c.slice)
    (reg12 _ _ ((prepare_read (by decide)).trans r3_12)) (put10 _ _)
  have sum3 : (c.slice) + sign_extend (m := 64) (0#12) = (c.slice) := BitVec.add_zero _
  rw [sum3] at ex3
  obtain ⟨h3,l4⟩ := l3.writeReg (j := 4) e .x10 (c.slice) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  have r4_10 : t4.regs.get? .x10 = some (c.slice) := advance_known _ _ _ _ _ (by decide)
  have r4_2 : t4.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r3_2
  let t5 := advanceRegister c.base 4 t4 .x12 (c.buf)
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 4 t4) _ (.Regidx 2) (.Regidx 12) 32#12 (c.frameBase)
    (read_x2 _ _ ((prepare_read (by decide)).trans r4_2)) (put12 _ _)
  have sum4 : (c.frameBase) + sign_extend (m := 64) (32#12) = (c.buf) := rfl
  rw [sum4] at ex4
  obtain ⟨h4,l5⟩ := l4.writeReg (j := 5) e .x12 (c.buf) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have r5_12 : t5.regs.get? .x12 = some (c.buf) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨h5,st⟩ := transfer5 e l5
  have edge5 : Recorded c (event c.base 5) t5 (enter c.base c.encoder 5 t5) := h5.recorded rfl
  refine ⟨_,edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (.done _)))))),⟨st,rfl,read_put _ _ _,?_,?_,?_,?_,?_⟩⟩
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r4_2)
  · rw [enter,read_put_other _ _ _ _ (by decide),read_put,linkAddress5]
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r4_10)
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r3_11))
  · exact (enter_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans r5_12

end Libp2p.ConnOut.RISCV64
