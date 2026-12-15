import Proofs.OnStreamResetRISCV64Transfer
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem enter (e : Boundary c p s) (h : found c.q) (d : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (send c) u ∧ Staged c p s u ∧ u.mem = (staged c p s).mem := by
  obtain ⟨sp,m,sel⟩ := d
  rw [if_pos h] at sel
  obtain ⟨l8,state,off⟩ := sel
  let v := word (slot c.q.row)
  let t9 := storeAdvanced p c.base 25 t c.slot v
  obtain ⟨h8,l9⟩ := l8.store (j:=26) (word:=v) (ptr:=c.frame) (a:=c.slot) e
    (.Regidx 15) (.Regidx 2) 8 rfl (.inr (.inl rfl)) (slot_aligned e) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp))
    (reg15 _ _ ((prepare_read (by decide)).trans off)) rfl
  have edge8 : Recorded c (event c.base 25 (some (c.slot,8))) t t9 := by
    apply h8.recorded
    change event c.base 25 ((t.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp]; rfl
  have sp9 : t9.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp
  let t10 := advanceRegister c.base 26 t9 .x11 c.slot
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=27) e .x11 c.slot rfl (by decide) rfl
    (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 8#12 c.frame
      (read_x2 _ _ ((prepare_read (by decide)).trans sp9)) (put11 _ _))
  have edge9 : Recorded c (event c.base 26) t9 t10 := h9.recorded rfl
  obtain ⟨h10,st⟩ := transfer e l10
  have edge10 : Recorded c (event c.base 27) t10 (enterChild c.base t10) := h10.recorded rfl

  refine ⟨enterChild c.base t10,edge8 (edge9 (edge10 (.done _))),⟨st,read_put _ _ _,?_,?_,?_,?_⟩,?_⟩
  · rw [enterChild,read_put_other _ _ _ _ (by decide),read_put,linkAddress]; rfl
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp9
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact state
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  exact VarintLength.RISCV64.patchWord_mem_congr t (saved c p s) (p.physical c.slot) v m

end Libp2p.OnStreamReset.RISCV64
