import Proofs.FreeKeptRISCV64Transfer
noncomputable section
namespace Libp2p.FreeKept.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 380000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {h : Node} {xs : List Node}

theorem enter (e : Boundary c p s) (d : ReadyAt c p s t (h::xs)) :
    ∃ u, Segment c.base c.caller t (before c h) u ∧ Staged c p s u ∧
      u.mem = (saved c p t h xs).mem := by
  obtain ⟨t5,first,l5,state5,sp5,off5,mem⟩ := nonempty e d
  have z := d.atHead.1 h List.mem_cons_self
  let t6 := advanceRegister c.base 5 t5 .x6 (c.state+h.offset)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x6 (c.state+h.offset) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_add _ _ _ (.Regidx 6) _ _ _
      (reg10 (prepared c.base 5 t5) _ ((prepare_read (by decide)).trans state5))
      (reg5 (prepared c.base 5 t5) _ ((prepare_read (by decide)).trans off5)) (put6 _ _))
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  have ptr6 : t6.regs.get? .x6 = some (c.state+h.offset) := advance_known _ _ _ _ _ (by decide)
  have current : loadWord p t6 (c.state+h.offset-8) = head xs := by
    rw [sameRead p (show t6.mem = t.mem from mem)]
    exact d.atHead.next
  have ok : c.writable (c.state+h.offset-8) := by rw [z.address]; exact stateWrite z.next
  have aligned : (c.state+h.offset-8).toNat % 8 = 0 := by
    rw [z.address]; exact aligned_offset _ _ e.stateAligned z.next.1
  have minus : ∀ a : Address, a + sign_extend (m:=64) (-8#12) = a - 8 := by
    intro a; rw [BitVec.sub_eq_add_neg]; rfl
  let t7 := advanceRegister c.base 6 t6 .x7 (head xs)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.state+h.offset) (a:=c.state+h.offset-8) (word:=head xs) e
    (.Regidx 6) (.Regidx 7) (-8) .x7 id rfl ⟨rfl,ok⟩ aligned (minus _)
    (reg6 _ _ ((prepare_read (by decide)).trans ptr6)) current put7 rfl (by decide) rfl
  have edge6 : Recorded c (event c.base 6 (some (c.state+h.offset-8,8))) t6 t7 := by
    apply h6.recorded
    change event c.base 6 ((t6.regs.get? .x6).map (fun x => (x + sign_extend (m:=64) (-8#12),8))) = _
    rw [ptr6]; simp only [Option.map_some,minus]
  have state7 : t7.regs.get? .x10 = some c.state := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact state5
  have next7 : t7.regs.get? .x7 = some (head xs) := advance_known _ _ _ _ _ (by decide)
  let t8 := storeAdvanced p c.base 7 t7 (c.state+1984) (head xs)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=head xs) (ptr:=c.state) (a:=c.state+1984) e
    (.Regidx 7) (.Regidx 10) 1984 rfl (stateWrite (keptSlot e.valid))
    (aligned_offset _ 1984 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans state7))
    (reg7 _ _ ((prepare_read (by decide)).trans next7)) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.state+1984,8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x10).map (fun x => (x + 1984#64,8))) = _
    rw [state7]; rfl
  have sp8 : t8.regs.get? .x2 = some c.frame := by
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp5
  have off8 : t8.regs.get? .x5 = some h.offset := by
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact off5
  let t9 := storeAdvanced p c.base 8 t8 c.slot h.offset
  obtain ⟨h8,l9⟩ := l8.store (j:=9) (word:=h.offset) (ptr:=c.frame) (a:=c.slot) e
    (.Regidx 5) (.Regidx 2) 16 rfl (.inr (.inl rfl)) (slot_aligned e) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp8))
    (reg5 _ _ ((prepare_read (by decide)).trans off8)) rfl
  have edge8 : Recorded c (event c.base 8 (some (c.slot,8))) t8 t9 := by
    apply h8.recorded
    change event c.base 8 ((t8.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [sp8]; rfl
  have sp9 : t9.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp8
  let t10 := advanceRegister c.base 9 t9 .x11 c.slot
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x11 c.slot rfl (by decide) rfl
    (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 16#12 c.frame
      (read_x2 _ _ ((prepare_read (by decide)).trans sp9)) (put11 _ _))
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  obtain ⟨h10,st⟩ := transfer e l10
  have edge10 : Recorded c (event c.base 10) t10 (enterLeaf c.base t10) := h10.recorded rfl
  have last : Segment c.base c.caller t5 ((before c h).drop 2) (enterLeaf c.base t10) :=
    edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (.done _))))))
  refine ⟨enterLeaf c.base t10,first.append last,⟨st,read_put _ _ _,?_,?_,?_,?_⟩,?_⟩
  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put,linkAddress]; rfl
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp9
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact state7
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have step := VarintLength.RISCV64.patchWord_mem_congr t5 t (p.physical (c.state+1984)) (head xs) mem
  change (patchWord t8 (p.physical c.slot) h.offset).mem = _
  unfold saved marshal storeWord
  exact VarintLength.RISCV64.patchWord_mem_congr t8 (patchWord t (p.physical (c.state+1984)) (head xs))
    (p.physical c.slot) h.offset step

end Libp2p.FreeKept.RISCV64
