import Proofs.GossipPeerUpRISCV64Ranges
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

theorem pop (e : Boundary c p s) (l47 : Live c p s t 63)
    (reg2at80 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t (c.frame+8) = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 63 (some (c.frame+8,8)),event c.base 64,event c.base 65]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t75 := advanceRegister c.base 63 t .x1 c.caller
  obtain ⟨h47,l48⟩ := l47.load (j := 64) (ptr := c.frame) (a := c.frame+8) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ⟨rfl,.inl (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩ (alignWrite e (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at80))
    link write_x1 rfl (by decide) rfl
  have edge47 : Recorded c (event c.base 63 (some (c.frame+8,8))) t t75 := by
    apply h47.recorded
    change event c.base 63 ((t.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [reg2at80]; rfl
  have reg2at81 : t75.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at80
  let t76 := advanceRegister c.base 64 t75 .x2 c.stack
  have effect48 := execute_stack_adjust (prepared c.base 64 t75) c.frame 112#12
    (by rw [prepare_read (by decide)]; exact reg2at81)
  have pop : c.frame + (112#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect48
  obtain ⟨h48,l49⟩ := l48.writeReg (j := 65) e .x2 c.stack rfl (by decide) rfl effect48
  have edge48 : Recorded c (event c.base 64) t75 t76 := h48.recorded rfl
  have reg1at82 : t76.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at82 : t76.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at82 : t76.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 65 t76) := l49.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 65 t76) c.caller (sequentialTarget c.base 65)
    (by rw [prepare_read (by decide)]; exact reg1at82) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge49 : Recorded c (event c.base 65) t76 (returns c.base c.caller t76) :=
    Edge.recorded (l49.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t76).regs.get? r = t76.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t76,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at82,
    (kept .x1 (by decide) (by decide)).trans reg1at82,
    (kept .x10 (by decide) (by decide)).trans reg10at82,rfl⟩
  · exact edge47 (edge48 (edge49 (.done _)))


theorem finish (e : Boundary c p s) (l62 : Live c p s t 62)
    (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.rest (spills c p s) t)
    :
    ∃ u, Segment c.base c.caller t (finishPath c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = t.mem ∧ Delta p c.owned s u := by
  let m62 := t
  have ex62 := Observed.RISCV64.execute_addi (prepared c.base 62 m62) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 62 m62) = .ok 0#64 _ from rfl) (put10 _ _)
  let m63 := advanceRegister c.base 62 m62 .x10 (0#64)
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x10 (0#64) rfl (by decide) rfl ex62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  have reg : m63.regs.get? .x2 = some c.frame :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  obtain ⟨w,tail,h,pc,stack,lr,code,mem⟩ := pop e l63 reg (advance_known _ _ _ _ _ (by decide)) (keep8 e (t:=m63) (d.same rfl))
  exact ⟨w,r62 tail,h,pc,stack,lr,code,mem,(ownedChange e d).same mem⟩

end Libp2p.GossipPeerUp.RISCV64
