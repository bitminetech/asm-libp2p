import Proofs.PeerEvictRISCV64Call

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem keepStack (e : Boundary c p s) {a : Address} (h : c.frameWord a) (v : Address) (m : Machine) :
    mappedBytes (p.view (patchWord m (p.physical c.output) v)) a 8 = mappedBytes (p.view m) a 8 := by
  apply mapped_outside_word
  intro i hi j hj
  rw [← e.contiguous _ (.inr rfl) j hj]
  exact e.frameOutput _ (e.frameSpan h i hi) _ (region_contains_offset _ e.outValid j hj)


theorem saved (e : Boundary c p s) (h : Resume c p s t) :
    mappedBytes (p.view t) c.frameBase 8 = c.caller := by
  have eq : mappedBytes (p.view t) c.frameBase 8 = mappedBytes (p.view (marked c p s)) c.frameBase 8 :=
    mapped_equal 8 (fun i hi => h.delta.protected e (.inl (e.frameSpan rfl i hi)))
  rw [eq,marked,keepStack e rfl]
  exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inl rfl))

theorem output (e : Boundary c p s) (h : Resume c p s t) :
    mappedBytes (p.view t) c.output 8 = result c.q := by
  refine (mapped_equal 8 ?_).trans (mapped_saved_word p (spills c p s) c.output (result c.q)
    (e.contiguous _ (.inr rfl)))
  exact fun i hi => h.delta.protected e (.inr (.inl (region_contains_offset _ e.outValid i hi)))

theorem finish (e : Boundary c p s) (h : Resume c p s t) :
    ∃ v, Segment c.base c.caller t (afterCall c) v ∧ Stable p s v ∧ v.regs.get? .PC = some c.caller ∧
      v.regs.get? .x2 = some c.stack ∧ v.regs.get? .x1 = some c.caller ∧
      v.regs.get? .x10 = some 0#64 ∧ v.mem = t.mem := by
  have l28 := h.live
  let t29 := advanceRegister c.base 28 t .x10 (0#64)
  obtain ⟨h28,l29⟩ := l28.writeReg (j := 29) e .x10 (0#64) rfl (by decide) rfl
    (IdxFind.RISCV64.constant _ _ (.Regidx 10) (0#12) (put10 _ _))
  have edge28 : Recorded c (event c.base 28) t t29 := h28.recorded rfl
  have reg2at29 : t29.regs.get? .x2 = some c.frameBase :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.sp
  let t30 := advanceRegister c.base 29 t29 .x1 c.caller
  obtain ⟨h29,l30⟩ := l29.load (j := 30) (ptr := c.frameBase) (a := c.frameBase) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl .frame (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at29))
    (saved (t := t) e h) write_x1 rfl (by decide) rfl
  have edge29 : Recorded c (event c.base 29 (some (c.frameBase,8))) t29 t30 := by
    apply h29.recorded
    change event c.base 29 ((t29.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at29]; simp
  have reg2at30 : t30.regs.get? .x2 = some (c.frameBase) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at29
  let t31 := advanceRegister c.base 30 t30 .x2 c.stack
  have effect30 := execute_stack_adjust (prepared c.base 30 t30) c.frameBase 16#12
    (by rw [prepare_read (by decide)]; exact reg2at30)
  have pop : c.frameBase + (16#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect30
  obtain ⟨h30,l31⟩ := l30.writeReg (j := 31) e .x2 c.stack rfl (by decide) rfl effect30
  have edge30 : Recorded c (event c.base 30) t30 t31 := h30.recorded rfl
  have reg1at31 : t31.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at31 : t31.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at31 : t31.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have prep : Stable p s (prepared c.base 31 t31) := l31.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 31 t31) c.caller (sequentialTarget c.base 31)
    (by rw [prepare_read (by decide)]; exact reg1at31) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge31 : Recorded c (event c.base 31) t31 (returns c.base c.caller t31) :=
    Edge.recorded (l31.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t31).regs.get? r = t31.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t31,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at31,
    (kept .x1 (by decide) (by decide)).trans reg1at31,
    (kept .x10 (by decide) (by decide)).trans reg10at31,rfl⟩
  exact edge28 (edge29 (edge30 (edge31 (.done _))))

end Libp2p.PeerEvict.RISCV64
