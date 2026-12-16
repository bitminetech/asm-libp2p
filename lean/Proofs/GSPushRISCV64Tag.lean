import Proofs.GSPushRISCV64Read
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem runTag (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (tagPhase c) u ∧
      Probe c p s u (if c.q.tag >>> 32 ≠ 1 then 38 else 8) ∧ u.regs.get? .x5 = some c.record := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-16#12) input
  have adjust : c.stack + (-16#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have sp1 : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : m1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let m2 := storeAdvanced p c.base 1 m1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have sp2 : m2.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp1


  have val2 : m2.regs.get? .x11 = some c.input :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.inputPtr)

  have st2 : m2.regs.get? .x10 = some c.state :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.statePtr)
  have data := fields e (t:=m2) rfl
  have p2 : m2.regs.get? .x11 = some (c.input) := val2
  have ok2 : c.readable (c.input+8) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m3 := advanceRegister c.base 2 m2 .x5 (word c.q.peer)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.input) (a:=c.input+8) (word:=word c.q.peer) e
    (.Regidx 11) (.Regidx 5) 8 .x5 id rfl ok2 (alignRead e ok2) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p2)) data.peer put5 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.input+8,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p2]; rfl
  have base3 : m3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m3,go_other,proceeded,redirected,advance_other,store_other,advance_known,st2]
  have v3 : m3.regs.get? .x5 = some (word c.q.peer) := by
    simp (disch := decide) only [m3,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add3 := Observed.RISCV64.execute_add (prepared c.base 3 m3) _
    (.Regidx 5) (.Regidx 10) (.Regidx 5) (c.state) (word c.q.peer)
    (reg10 _ _ ((prepare_read (by decide)).trans base3))
    (reg5 _ _ ((prepare_read (by decide)).trans v3)) (put5 _ _)
  let m4 := advanceRegister c.base 3 m3 .x5 (c.record)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x5 (c.record) rfl (by decide) rfl add3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have p4 : m4.regs.get? .x5 = some (c.record) := by
    simp (disch := decide) only [m4,m3,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok4 : c.readable (c.record) 8 := ⟨rfl,(.inr (.inr (.inr (tagSlot e.valid))))⟩
  let m5 := advanceRegister c.base 4 m4 .x6 (c.q.tag)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.record) (a:=c.record) (word:=c.q.tag) e
    (.Regidx 5) (.Regidx 6) 0 .x6 id rfl ok4 (alignRead e ok4) (BitVec.add_zero _)
    (reg5 _ _ ((prepare_read (by decide)).trans p4)) data.tag put6 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.record,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x5).map (fun x => (x + (0#64),8))) = _
    rw [p4]; simp only [Option.map_some,BitVec.add_zero]
  have v5 : m5.regs.get? .x6 = some (c.q.tag) := by
    simp (disch := decide) only [m5,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have sh := execute_srli (prepared c.base 5 m5) _ (.Regidx 6) (.Regidx 6) c.q.tag
    (reg6 _ _ ((prepare_read (by decide)).trans v5)) (put6 _ _)
  let m6 := advanceRegister c.base 5 m5 .x6 (c.q.tag >>> 32)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x6 (c.q.tag >>> 32) rfl (by decide) rfl sh
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have add6 := Observed.RISCV64.execute_addi (prepared c.base 6 m6) _
    (.Regidx 0) (.Regidx 7) (1) (0) rfl (put7 _ _)
  let m7 := advanceRegister c.base 6 m6 .x7 (1)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x7 (1) rfl (by decide) rfl add6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have a7 : m7.regs.get? .x6 = some (c.q.tag >>> 32) := by
    simp (disch := decide) only [m7,m6,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have b7 : m7.regs.get? .x7 = some (1) := by
    simp (disch := decide) only [m7,m6,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  let m8 := go c.base 7 38 m7 (c.q.tag >>> 32 ≠ 1)
  obtain ⟨h7,l8⟩ := l7.choose (j:=38) (k:=8) e rfl (c.q.tag >>> 32 ≠ 1)
    (branch7 e l7 a7 b7)
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  refine ⟨m8,r0 ( r1 ( r2 ( r3 ( r4 ( r5 ( r6 ( r7 ( .done _)))))))),⟨l8,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,
    go_other,go_mem,advance_other,store_other,advance_known,st2,val2,sp2]
  all_goals rfl
end Libp2p.GSPush.RISCV64
