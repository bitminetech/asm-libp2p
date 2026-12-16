import Proofs.GSRpcRISCV64Held
noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem pop (e : Boundary c p s) (l49 : Live c p s t 49)
    (reg2at49 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 49 (some (c.frame,8)),event c.base 50,event c.base 51]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t50 := advanceRegister c.base 49 t .x1 c.caller
  obtain ⟨h49,l50⟩ := l49.load (j := 50) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at49))
    link write_x1 rfl (by decide) rfl
  have edge49 : Recorded c (event c.base 49 (some (c.frame,8))) t t50 := by
    apply h49.recorded
    change event c.base 49 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at49]; simp
  have reg2at50 : t50.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at49
  let t51 := advanceRegister c.base 50 t50 .x2 c.stack
  have effect50 := execute_stack_adjust (prepared c.base 50 t50) c.frame 32#12
    (by rw [prepare_read (by decide)]; exact reg2at50)
  have pop : c.frame + (32#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect50
  obtain ⟨h50,l51⟩ := l50.writeReg (j := 51) e .x2 c.stack rfl (by decide) rfl effect50
  have edge50 : Recorded c (event c.base 50) t50 t51 := h50.recorded rfl
  have reg1at51 : t51.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at51 : t51.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at51 : t51.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 51 t51) := l51.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 51 t51) c.caller (sequentialTarget c.base 51)
    (by rw [prepare_read (by decide)]; exact reg1at51) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge51 : Recorded c (event c.base 51) t51 (returns c.base c.caller t51) :=
    Edge.recorded (l51.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t51).regs.get? r = t51.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t51,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at51,
    (kept .x1 (by decide) (by decide)).trans reg1at51,
    (kept .x10 (by decide) (by decide)).trans reg10at51,rfl⟩
  exact edge49 (edge50 (edge51 (.done _)))



theorem finish (e : Boundary c p s) (h : Ready c p s t 47 (place c.q) (encoded c p s)) :
    ∃ u, Segment c.base c.caller t (exitPhase c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = (result c p s).mem := by
  let m47 := t
  obtain ⟨l47,sp,arg,xreg,mem⟩ := h
  have ptr47 : m47.regs.get? .x11 = some (c.input) := arg
  have src47 : m47.regs.get? .x12 = some (place c.q) := xreg
  have ok47 : c.writable (c.input+8) := (.inr (.inl (.inr (.inl rfl))))
  let m48 := storeAdvanced p c.base 47 m47 (c.input+8) (place c.q)
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (word:=place c.q) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 12) (.Regidx 11) 8 rfl ok47 (alignWrite e ok47) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr47))
    (reg12 _ _ ((prepare_read (by decide)).trans src47)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.input+8,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr47]; rfl
  have add48 := Observed.RISCV64.execute_addi (prepared c.base 48 m48) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m49 := advanceRegister c.base 48 m48 .x10 (0)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x10 (0) rfl (by decide) rfl add48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have v49 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m47,sp,arg,xreg]

  have mu : m49.mem = (result c p s).mem := by
    rw [resultEq]
    exact storeEq mem _ _ p
  have ra : loadWord p m49 c.frame = c.caller := by rw [sameRead p mu]; exact link e
  obtain ⟨u,g,st,pc,stack,ret,zero,m⟩ := pop e l49 v49 (advance_known _ _ _ _ _ (by decide)) ra
  exact ⟨u,r47 (r48 g),st,pc,stack,ret,zero,m.trans mu⟩

end Libp2p.GSRpc.RISCV64
