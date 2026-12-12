import Proofs.QResetRISCV64Reserve

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs patchWord patchWord_mem_congr)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 5800000
set_option linter.unusedSectionVars false

attribute [local irreducible] patchWord

abbrev Snapshot (p : Mapping) (s : Machine) (a : Address) :=
  mappedBytes (p.view s) a 8

private def spill (c : Call) (p : Mapping) (s : Machine) (at_ : Nat) (word : Address) :=
  patchWord s (p.physical (c.slot at_)) word

theorem stack_kind {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Snapshot p (stackWrites c p s) c.frameBase = kind := by
  have zero : c.slot 0 = c.frameBase := BitVec.add_zero _
  rw [← zero]
  change Snapshot p (spill c p (spill c p _ 0 kind) 8 (BitVec.ofNat 64 size)) (c.slot 0) = kind
  simp only [Snapshot, spill]
  rw [frame_other_word b (off := 0) (other := 8)
    (by decide) (by decide) (.inl (by decide)) (.inl ⟨1, rfl⟩)]
  exact written_word b (.inl ⟨0, rfl⟩) kind

theorem stack_size {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Snapshot p (stackWrites c p s) (c.slot 8) = BitVec.ofNat 64 size :=
  written_word b (.inl ⟨1, rfl⟩) _

theorem stack_header {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    (off : Nat) (bound : off + 8 ≤ c.request.header.size.toNat) :
    Snapshot p (stackWrites c p s) (c.queue off) = Snapshot p s (c.queue off) := by
  simp only [Snapshot, stackWrites]
  rw [frame_state_word b bound (other := 8) (by decide) (.inl ⟨1, rfl⟩),
    frame_state_word b bound (other := 0) (by decide) (.inl ⟨0, rfl⟩),
    frame_state_word b bound (other := 32) (by decide) (.inl ⟨4, rfl⟩),
    frame_state_word b bound (other := 24) (by decide) (.inl ⟨3, rfl⟩),
    frame_state_word b bound (other := 40) (by decide) (.inl ⟨5, rfl⟩)]

def reserved (c : Call) (p : Mapping) (s : Machine) : Machine :=
  QEvent.RISCV64.resultState c.offer p (stackWrites c p s)

private theorem same_result_mem (c : Call) (p : Mapping) {s t : Machine}
    (same : s.mem = t.mem) :
    (QEvent.RISCV64.resultState c.offer p s).mem =
      (QEvent.RISCV64.resultState c.offer p t).mem := by
  unfold QEvent.RISCV64.resultState
  cases QEvent.reference c.offer.request with
  | none => exact same
  | some ch =>
    apply patchWord_mem_congr
    apply patchWord_mem_congr
    apply patchWord_mem_congr
    apply patchWord_mem_congr
    apply patchWord_mem_congr
    exact same

private theorem closed_return {base stop : Address} {safe : Address → Prop} {s t : Machine}
    {events : List QEvent.RISCV64.Observation}
    (run : QEvent.RISCV64.ClosedExecution base stop safe s events t) :
    t.regs.get? .PC = some stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ ih => exact ih

theorem reserve {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    ∃ t, Closed c p (prefixTrace c ++ QEvent.RISCV64.trace c.offer) s t ∧
      Stable p s t ∧ t.regs.get? .PC = some (sitePC c.base 12) ∧
      t.regs.get? .x10 = some (status c.request) ∧ t.regs.get? .x2 = some c.frameBase ∧
      t.mem = (reserved c p s).mem := by
  obtain ⟨u, pre, active, q0, q1, q2, memory⟩ := setup_before_call b
  let v := enterLeaf c.base u
  have closed : Closed c p [wrapperEvent c 11] u v :=
    .next (fun peers safe => Step.wrapper 11 (b.enter active peers safe)) (.done _)
  have vstable := ((active.stable.put .nextPC (sequential c.base 11) rfl).put .nextPC
    (leaf c.base) rfl).put .x1 (sequential c.base 11) rfl |>.put .PC (leaf c.base) rfl
  have vp : v.regs.get? .PC = some c.offer.base := read_put _ _ _
  have link : v.regs.get? .x1 = some c.offer.stop := by
    rw [show v = put (put (put (prepare c.base 11 u) .nextPC (leaf c.base)) .x1
      (sequential c.base 11)) .PC (leaf c.base) from rfl]
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  have arg (r : Register) (a : RegisterType r) (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1)
      (was : u.regs.get? r = some a) : v.regs.get? r = some a := by
    change (put (put (put (prepare c.base 11 u) .nextPC (leaf c.base)) .x1
      (sequential c.base 11)) .PC (leaf c.base)).regs.get? r = some a
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ ra, read_put_other _ _ _ _ next,
      prepare_read next]
    exact was
  have sameMemory : v.mem = (stackWrites c p s).mem := memory
  have sameView : p.view v = p.view (stackWrites c p s) := by
    unfold Discv5.RISCV64.LinuxRAM.Placement.view
    rw [sameMemory]
  have header : 24 ≤ c.request.header.size.toNat := by
    have h := b.layout.2.1
    change 24 + _ ≤ _ at h
    omega
  have boundary := b.leafBoundary (t := v) vstable
    (arg .x10 _ (by decide) (by decide) (by decide) q0)
    (arg .x11 _ (by decide) (by decide) (by decide) q1)
    (arg .x12 _ (by decide) (by decide) (by decide) q2)
    (by rw [sameView]; exact stack_kind b)
    (by rw [sameView]; exact stack_size b)
    (by rw [sameView]; exact (stack_header b 0 (by omega)).trans b.sizeWord)
    (by rw [sameView]; exact (stack_header b 16 (by omega)).trans b.countWord)
  obtain ⟨t, ran, stable, ret, mem⟩ := QEvent.RISCV64.closed_refinement
    boundary active.loaded.leaf (by
      change v.regs.get? .PC = some (c.offer.base + 0#64)
      rw [BitVec.add_zero]
      exact vp) link
  have returned : t.regs.get? .PC = some (sitePC c.base 12) := (closed_return ran).trans (congrArg some (pc_next _ 11 12 rfl))
  have result : QEvent.status c.offer.request = status c.request := by
    unfold QEvent.status status
    change (if (reservation c.request).enough then 0#64 else 1) = _
    by_cases fits : c.request.fits
    · simp [fits, (reservation_fits _ b.layout).mpr fits]
    · exact if_neg (fun h => fits ((reservation_fits _ b.layout).mp h)) |>.trans (if_neg fits).symm
  have fullSetup : Closed c p (prefixTrace c) s v := pre.closed.append closed
  exact ⟨t, fullSetup.append (lift_leaf b ran), stable_extend vstable stable,
    returned, ret.trans (congrArg some result),
    (stable.1.registers .x2 rfl).trans (arg .x2 _ (by decide) (by decide) (by decide) active.stack),
    mem.trans (same_result_mem c p sameMemory)⟩

end Libp2p.QReset.RISCV64
