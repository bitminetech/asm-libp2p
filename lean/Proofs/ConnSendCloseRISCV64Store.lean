import Proofs.ObservedRISCV64
import Proofs.ConnSendCloseRISCV64Ready
noncomputable section
namespace Libp2p.ConnSendClose.RISCV64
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



theorem deferClose (e : Boundary c p s) (d : Ready c p s t 20 (c.q.flags) s) (h : updated c.q = pending c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 20] u ∧
      Ready c p s u 21 (updated c.q) s := by
  let t20 := t
  have l20 := d.live
  let m20 := prepared c.base 20 t20
  have lhs20 := reg13 m20 _ ((prepare_read (by decide)).trans d.flags)
  have ex20 := BehaviourPenalty.RISCV64.execute_ori m20 _ (.Regidx 13) (.Regidx 13) 512 _ lhs20 (put13 m20 _)
  let t21 := advanceRegister c.base 20 t20 .x13 (pending c.q)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x13 (pending c.q) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  have r10at21 : t21.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t21,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at21 : t21.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t21,advance_other,proceeded,redirected,store_other]
    exact d.out
  refine ⟨t21,?_,l21,r10at21,r11at21,by intro bad;exact False.elim ((by decide : ¬(21 : Fin 24).val < 12) bad),by rw [h]; exact (advance_known _ _ _ _ _ (by decide)),d.mem⟩
  exact edge20 (.done _)

theorem commit (e : Boundary c p s) {m : Machine} (d : Ready c p s t 21 (updated c.q) m) :
    ∃ u, Segment c.base c.caller t [event c.base 21 (some (c.state+8,8))] u ∧
      Ready c p s u 22 (updated c.q) (storeWord p m (c.state+8) (updated c.q)) := by
  let t21 := t
  have l21 := d.live
  let t22 := storeAdvanced p c.base 21 t21 (c.state+8) (updated c.q)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (ptr:=c.state) (a:=c.state+8) (word:=updated c.q) e
    (.Regidx 13) (.Regidx 10) 8 rfl (.inl rfl) (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans d.st))
    (reg13 _ _ ((prepare_read (by decide)).trans d.flags)) rfl
  have edge21 : Recorded c (event c.base 21 (some (c.state+8,8))) t21 t22 := by
    apply h21.recorded
    change event c.base 21 ((t21.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [d.st]; rfl
  have r10at22 : t22.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t22,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at22 : t22.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t22,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at22 : t22.regs.get? .x13 = some (updated c.q) := by
    simp (disch := decide) only [t22,advance_other,proceeded,redirected,store_other]
    exact d.flags
  have mem21 := storeEq (t:=t21) d.mem (c.state+8) (updated c.q) p
  refine ⟨t22,?_,l22,r10at22,r11at22,by intro bad;exact False.elim ((by decide : ¬(22 : Fin 24).val < 12) bad),r13at22,mem21⟩
  exact edge21 (.done _)


end Libp2p.ConnSendClose.RISCV64
