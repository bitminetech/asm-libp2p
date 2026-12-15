import Proofs.ObservedRISCV64
import Proofs.QFinNotifyRISCV64Ready
noncomputable section
namespace Libp2p.QFinNotify.RISCV64
open Libp2p.StreamRemoteFin hiding word
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem hidden (e : Boundary c p s) (d : Ready c p s t 14 (marked c.q) s) (ha : c.q.kind = 3#64) (hr : ¬reported c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 14,event c.base 15] u ∧
      Ready c p s u 31 (updated c.q) s := by
  let t14 := t
  have l14 := d.live
  let m14 := prepared c.base 14 t14
  have lhs14 := reg13 m14 _ ((prepare_read (by decide)).trans d.flags)
  have ex14 := ShellSize.RISCV64.execute_andi m14 _ (.Regidx 13) (.Regidx 14) 128 _ lhs14 (put14 m14 _)
  let t15 := advanceRegister c.base 14 t14 .x14 (marked c.q &&& 128#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 (marked c.q &&& 128#64) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have ex15 := branch15 e l15 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex15
  erw [if_pos ((reportTest _).mpr hr)] at ex15
  let t16 := redirect c.base 15 31 t15
  obtain ⟨h15,l16⟩ := l15.taken (j:=31) e ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have r10at16 : t16.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at16 : t16.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at16 : t16.regs.get? .x13 = some (marked c.q) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact d.flags
  refine ⟨t16,?_,l16,r10at16,r11at16,by intro bad;exact False.elim ((by decide : ¬(31 : Fin 36).val < 25) bad),by rw [updated,if_neg (isApp ha)]; exact r13at16,d.mem⟩
  exact edge14 (edge15 (.done _))

theorem visible (e : Boundary c p s) (d : Ready c p s t 14 (marked c.q) s) (ha : c.q.kind = 3#64) (hr : reported c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 14,event c.base 15] u ∧
      Ready c p s u 16 (updated c.q) s := by
  let t14 := t
  have l14 := d.live
  let m14 := prepared c.base 14 t14
  have lhs14 := reg13 m14 _ ((prepare_read (by decide)).trans d.flags)
  have ex14 := ShellSize.RISCV64.execute_andi m14 _ (.Regidx 13) (.Regidx 14) 128 _ lhs14 (put14 m14 _)
  let t15 := advanceRegister c.base 14 t14 .x14 (marked c.q &&& 128#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 (marked c.q &&& 128#64) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have ex15 := branch15 e l15 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex15
  erw [if_neg (mt (reportTest _).mp (Classical.not_not.mpr hr))] at ex15
  let t16 := proceed c.base 15 t15
  obtain ⟨h15,l16⟩ := l15.fall (j:=16) e rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have r10at16 : t16.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at16 : t16.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at16 : t16.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at16 : t16.regs.get? .x13 = some (marked c.q) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact d.flags
  refine ⟨t16,?_,l16,r10at16,r11at16,fun _ => r5at16,by rw [updated,if_neg (isApp ha)]; exact r13at16,d.mem⟩
  exact edge14 (edge15 (.done _))

end Libp2p.QFinNotify.RISCV64
