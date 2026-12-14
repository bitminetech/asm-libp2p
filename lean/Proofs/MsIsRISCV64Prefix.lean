import Proofs.MsIsRISCV64Setup

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord region_contains_offset)
open MplexHeader.RISCV64 (mapped_equal)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem storeKeeps {c : Call} {p : Placement} {s t : Machine} {i : Fin 24}
    (e : Entry c p s) {a b : Address} {r : Region} (allowed : c.writable a)
    (safe : ∀ w, (w = c.frame ∨ w = c.outputRegion) →
      Span w a 8 → MplexHeader.RISCV64.physicalApart p w r)
    (inside : Span r b 8) (value : Address) :
    mappedBytes (p.view (storeAdvanced p c.base i t a value)) b 8 = mappedBytes (p.view t) b 8 := by
  have same : p.view (storeAdvanced p c.base i t a value) =
      p.view (patchWord t (p.physical a) value) := by
    simp only [Placement.view, stored_mem]
  rw [same]
  apply mapped_equal
  intro j hj
  change ((patchWord t (p.physical a) value).mem[(p.physical (b + BitVec.ofNat 64 j)).toNat]?).getD 0 =
    (t.mem[(p.physical (b + BitVec.ofNat 64 j)).toNat]?).getD 0
  rw [patchWord_outside]
  intro k hk
  rw [← e.contiguous a allowed k hk]
  intro hit
  rcases e.writableSpan allowed with span | span
  · exact safe c.frame (Or.inl rfl) span _ (span k hk) _ (inside j hj) hit.symm
  · exact safe c.outputRegion (Or.inr rfl) span _ (span k hk) _ (inside j hj) hit.symm

theorem storeKeepsInput {c : Call} {p : Placement} {s t : Machine} {i : Fin 24}
    (e : Entry c p s) {a b : Address} {r : Region} (allowed : c.writable a)
    (listed : r ∈ c.inputs) (inside : Span r b 8) (value : Address) :
    mappedBytes (p.view (storeAdvanced p c.base i t a value)) b 8 = mappedBytes (p.view t) b 8 := by
  apply storeKeeps e allowed _ inside
  intro w origin _
  have member : r ∈ c.code ++ c.inputs ++ [c.returnText] :=
    List.mem_append_left _ (List.mem_append_right _ listed)
  rcases origin with rfl | rfl
  · exact e.framePrivate r (List.mem_append_left _ (List.mem_append_right _ listed))
  · exact e.outputPrivate r member

theorem lengthSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    Span c.lengthRegion c.length 8 := by
  intro i hi
  exact region_contains_offset _ (e.valid c.lengthRegion (by simp [Call.protected, Call.inputs])) i hi

theorem entryPrefix {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    ∃ t1 t2 t3 t4 t5,
      ClosedStep c p 0 s t1 ∧ ClosedStep c p 1 t1 t2 ∧ ClosedStep c p 2 t2 t3 ∧
      ClosedStep c p 3 t3 t4 ∧ ClosedStep c p 4 t4 t5 ∧ AtSite c p s t5 5 ∧
      t5.regs.get? .x2 = some c.job ∧ t5.regs.get? .x5 = some c.count ∧
      t5.regs.get? .x6 = some (128#64) ∧ t5.regs.get? .x10 = some c.record ∧
      t5.regs.get? .x11 = some c.right ∧ t5.regs.get? .x13 = some c.out ∧
      t5.mem = (patchWord (patchWord s (p.physical (c.slot 8)) c.returnPC) (p.physical c.out) 0).mem := by
  let t1 := advanceRegister c.base 0 s .x2 c.job
  let t2 := storeAdvanced p c.base 1 t1 (c.slot 8) c.returnPC
  let t3 := advanceRegister c.base 2 t2 .x5 c.count
  let t4 := storeAdvanced p c.base 3 t3 c.out 0
  let t5 := advanceRegister c.base 4 t4 .x6 (128#64)
  have start := entrySite e
  have scene1 : AtSite c p s t1 1 := start.register .x2 c.job rfl rfl
  have scene2 : AtSite c p s t2 2 := scene1.store e _ _ (slot_permitted c 8) rfl
  have scene3 : AtSite c p s t3 3 := scene2.register .x5 c.count rfl rfl
  have scene4 : AtSite c p s t4 4 := scene3.store e _ _ (Or.inr rfl) rfl
  have scene5 : AtSite c p s t5 5 := scene4.register .x6 (128#64) rfl rfl
  have job1 : t1.regs.get? .x2 = some c.job := updated _ (by decide)
  have link1 : t1.regs.get? .x1 = some c.returnPC :=
    (unchanged (base := c.base) (i := 0) (s := s) (r := .x2) c.job (by decide) (by decide) (by decide)).trans e.link
  have len2 : t2.regs.get? .x12 = some c.length :=
    (stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (c.slot 8) c.returnPC (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 0) (s := s) (r := .x2) c.job (by decide) (by decide) (by decide)).trans e.lengthArg)
  have out3 : t3.regs.get? .x13 = some c.out :=
    (unchanged (base := c.base) (i := 2) (s := t2) (r := .x5) c.count (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (c.slot 8) c.returnPC (by decide) (by decide)).trans
        ((unchanged (base := c.base) (i := 0) (s := s) (r := .x2) c.job (by decide) (by decide) (by decide)).trans e.outputArg))
  have count2 : mappedBytes (p.view t2) c.length 8 = c.count :=
    (storeKeepsInput (t := t1) (i := 1) e (slot_permitted c 8) (by simp [Call.inputs]) (lengthSpan e) _).trans e.countWord
  have slot8 : c.job + 48#64 = c.slot 8 := stack_index c 8 (by decide)
  have lenAligned := e.abiAligned c.length (by simp)
  have outAligned := e.abiAligned c.out (by simp)
  refine ⟨t1, t2, t3, t4, t5, ?_, ?_, ?_, ?_, ?_, scene5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ClosedStep.writeRegister e start.stable start.loaded 0 start.pc .x2 c.job (by decide) rfl
    intro m same
    have fact := MplexHeader.RISCV64.execute_stack_adjust m c.stack (-64#12)
      (read_prepared (base := c.base) (i := 0) (s := s) same (by decide) e.stackReg)
    have adjust : c.stack + (-64#12).signExtend 64 = c.job := by
      change c.stack + (-64#64) = c.stack - 64#64
      rw [BitVec.sub_eq_add_neg]
    exact fact.trans (congrArg (fun x => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put m .x2 x)) adjust)
  · apply ClosedStep.store e scene1.stable scene1.loaded 1 scene1.pc (.Regidx 1) (.Regidx 2) 48 rfl
      c.job (c.slot 8) slot8 (slot_permitted c 8) (stack_slot c 8 e.stackAligned e.stackLower) c.returnPC
    · intro m same
      exact read2 m _ (read_prepared (base := c.base) (i := 1) (s := t1) same (by decide) job1)
    · intro m same
      exact read1 m _ (read_prepared (base := c.base) (i := 1) (s := t1) same (by decide) link1)
    · change Observation.mk _ _ ((t1.regs.get? .x2).map fun a => (true,a+48#64,8)) = _
      rw [job1]
      exact congrArg (fun a => Observation.mk _ _ (some (true,a,8))) slot8
  · apply ClosedStep.load e scene2.stable scene2.loaded 2 scene2.pc .x5 c.count id (by decide)
      (.Regidx 12) (.Regidx 5) 0 rfl c.length c.length (BitVec.add_zero _) (.inr (.inl rfl))
      lenAligned count2
    · exact ⟨c.lengthRegion, by simp [Call.protected, Call.inputs], lengthSpan e⟩
    · intro m same
      have known := read_prepared (base := c.base) (i := 2) (s := t2) same (by decide) len2
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
        exact run_read m .x12 _ known
    · intro m
      rfl
    · change Observation.mk _ _ ((t2.regs.get? .x12).map fun a => (false,a,8)) = _
      rw [len2]
      rfl
  · apply ClosedStep.store e scene3.stable scene3.loaded 3 scene3.pc (.Regidx 0) (.Regidx 13) 0 rfl
      c.out c.out (BitVec.add_zero _) (Or.inr rfl) outAligned 0
    · intro m same
      have known := read_prepared (base := c.base) (i := 3) (s := t3) same (by decide) out3
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
        exact run_read m .x13 _ known
    · intro m _
      rfl
    · change Observation.mk _ _ ((t3.regs.get? .x13).map fun a => (true,a,8)) = _
      rw [out3]
      rfl
  · apply ClosedStep.writeRegister e scene4.stable scene4.loaded 4 scene4.pc .x6 (128#64) (by decide) rfl
    intro m _
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 6) 128 0 rfl rfl
  · exact (unchanged (base := c.base) (i := 4) (s := t4) (r := .x6) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 3) (s := t3) c.out 0 (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 2) (s := t2) (r := .x5) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (c.slot 8) _ (by decide) (by decide)).trans job1)))
  · exact (unchanged (base := c.base) (i := 4) (s := t4) (r := .x6) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 3) (s := t3) c.out 0 (by decide) (by decide)).trans
      (updated (base := c.base) (i := 2) (s := t2) _ (by decide)))
  · exact updated (base := c.base) (i := 4) (s := t4) _ (by decide)
  · exact (unchanged (base := c.base) (i := 4) (s := t4) (r := .x6) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 3) (s := t3) c.out 0 (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 2) (s := t2) (r := .x5) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (c.slot 8) _ (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 0) (s := s) (r := .x2) _ (by decide) (by decide) (by decide)).trans e.recordArg))))
  · exact (unchanged (base := c.base) (i := 4) (s := t4) (r := .x6) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 3) (s := t3) c.out 0 (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 2) (s := t2) (r := .x5) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (c.slot 8) _ (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 0) (s := s) (r := .x2) _ (by decide) (by decide) (by decide)).trans e.rightArg))))
  · exact (unchanged (base := c.base) (i := 4) (s := t4) (r := .x6) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 3) (s := t3) c.out 0 (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 2) (s := t2) (r := .x5) _ (by decide) (by decide) (by decide)).trans
      ((stored_reg (p := p) (base := c.base) (i := 1) (s := t1) (c.slot 8) _ (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 0) (s := s) (r := .x2) _ (by decide) (by decide) (by decide)).trans e.outputArg))))
  · rfl

end Libp2p.MsIs.RISCV64
