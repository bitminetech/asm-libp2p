import Proofs.ConnFreeRISCV64Frame
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem countValue (e : Boundary c p s)
    (mem : t.mem = (clear (storeWord p) (zero32 p) c.state c.q (spills c p s)).mem) :
    loadWord p t (c.state+1584) = word c.q.live := by
  unfold loadWord
  refine (mapped_equal 8 ?_).trans e.inputs.2.2.1
  intro i hi
  have bytex := heapByte e (countSlot e.valid) hi
  have gap := e.valid.lower
  have lim := e.valid.limit
  have extent := e.valid.heap.extent
  unfold HeapFree.Request.extent at extent
  have flagAway (j : Nat) (hj : j < 4) :
      p.physical (address (c.state+1584) i) ≠ p.physical (c.record+4) + word j := by
    intro eq
    have bad := e.injective _ _ (.inl bytex) (flagOwned e _ hj) (eq.trans (e.flagContiguous _ hj).symm)
    unfold Call.record record address word HeapFree.word at bad
    bv_omega
  have dataAway (j : Nat) (hj : j < 8) :
      p.physical (address (c.state+1584) i) ≠ p.physical (c.record+128) + word j := by
    intro eq
    have bad := e.injective _ _ (.inl bytex) (wordOwned e (dataOK e) _ hj)
      (eq.trans (e.contiguous _ (dataOK e) _ hj).symm)
    unfold Call.record record address word HeapFree.word at bad
    bv_omega
  have spAway (j : Nat) (hj : j < 8) :
      p.physical (address (c.state+1584) i) ≠ p.physical c.frame + word j := by
    intro eq
    have bad := e.injective _ _ (.inl bytex) (.inr (frameByte e hj))
      (eq.trans (e.contiguous _ (.inl rfl) _ hj).symm)
    exact e.disjoint _ bytex (bad.symm ▸ frameByte e hj)
  change (t.mem[(p.physical (address (c.state+1584) i)).toNat]?).getD 0 =
    (s.mem[(p.physical (address (c.state+1584) i)).toNat]?).getD 0
  rw [mem]
  unfold clear spills zero32 storeWord
  rw [← show c.record = record c.state c.q from rfl,MuxRst.RISCV64.patchU32_outside _ _ _ _ flagAway,
    ShellPollSet.RISCV64.patchWord_outside _ _ _ _ dataAway,ShellPollSet.RISCV64.patchWord_outside _ _ _ _ spAway]

theorem debitCount (e : Boundary c p s) (l7 : Live c p s t 7)
    (state : t.regs.get? .x10 = some c.state) (sp : t.regs.get? .x2 = some c.frame)
    (data : t.regs.get? .x6 = some c.q.heap.offset)
    (mem : t.mem = (clear (storeWord p) (zero32 p) c.state c.q (spills c p s)).mem) :
    ∃ u, Segment c.base c.caller t (((before c).drop 7).take 3) u ∧ Live c p s u 10 ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x6 = some c.q.heap.offset ∧
      u.mem = (debit (storeWord p) c.state c.q
        (clear (storeWord p) (zero32 p) c.state c.q (spills c p s))).mem := by
  have align : (c.state+1584).toNat % 8 = 0 := aligned_offset _ 1584 e.stateAligned (by decide)
  let t8 := advanceRegister c.base 7 t .x7 (word c.q.live)
  obtain ⟨h7,l8⟩ := l7.load (j := 8) (ptr := c.state) (a := c.state+1584) (word := word c.q.live) e
    (.Regidx 10) (.Regidx 7) 1584 .x7 id rfl ⟨rfl,.inr (countOK e)⟩ align rfl
    (reg10 _ _ ((prepare_read (by decide)).trans state)) (countValue e mem) put7 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.state+1584,8))) t t8 := by
    apply h7.recorded
    change event c.base 7 ((t.regs.get? .x10).map (fun x => (x + 1584#64,8))) = _
    rw [state]; rfl
  have val8 : t8.regs.get? .x7 = some (word c.q.live) := advance_known _ _ _ _ _ (by decide)
  let t9 := advanceRegister c.base 8 t8 .x7 (word (c.q.live-1))
  have ex := Observed.RISCV64.execute_addi (prepared c.base 8 t8) _ (.Regidx 7) (.Regidx 7) (-1#12)
    (word c.q.live) (reg7 _ _ ((prepare_read (by decide)).trans val8)) (put7 _ _)
  have red : word c.q.live + sign_extend (m := 64) (-1#12) = word (c.q.live-1) := by
    rw [←debitWord e.valid,BitVec.sub_eq_add_neg]; rfl
  rw [red] at ex
  obtain ⟨h8,l9⟩ := l8.writeReg (j := 9) e .x7 (word (c.q.live-1)) rfl (by decide) rfl ex
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have val9 : t9.regs.get? .x7 = some (word (c.q.live-1)) := advance_known _ _ _ _ _ (by decide)
  have ptr : t9.regs.get? .x10 = some c.state := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact state
  let t10 := storeAdvanced p c.base 9 t9 (c.state+1584) (word (c.q.live-1))
  obtain ⟨h9,l10⟩ := l9.store (j := 10) (word := word (c.q.live-1)) (ptr := c.state)
    (a := c.state+1584) e (.Regidx 7) (.Regidx 10) 1584 rfl (countOK e) align rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr)) (reg7 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have edge9 : Recorded c (event c.base 9 (some (c.state+1584,8))) t9 t10 := by
    apply h9.recorded
    change event c.base 9 ((t9.regs.get? .x10).map (fun x => (x + 1584#64,8))) = _
    rw [ptr]; rfl
  refine ⟨t10,edge7 (edge8 (edge9 (.done _))),l10,?_,?_,?_,?_⟩
  · exact (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ptr
  · rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  · rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact data
  unfold debit
  change (patchWord t (p.physical (c.state+1584)) (word (c.q.live-1))).mem = _
  unfold storeWord
  exact VarintLength.RISCV64.patchWord_mem_congr t
    (clear (storeWord p) (zero32 p) c.state c.q (spills c p s))
    (p.physical (c.state+1584)) (word (c.q.live-1)) mem

end Libp2p.ConnFree.RISCV64
