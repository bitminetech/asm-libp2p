import Proofs.OutDropRISCV64Projection
import Proofs.OutDropRISCV64Plan

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

open Copy.RISCV64 (memoryView memoryView_address addr_offset_nat span_slice copyBytes copyWords
  payloadMachine)

theorem payloadSpan (e : Entry c p s) : Span c.payloadRegion c.payload capacity :=
  fun _ hi => region_contains_offset c.payloadRegion (payloadFit e) _ hi

theorem beforeBytes (e : Entry c p s) (h : Ready c p s t) {i : Nat} (hi : i < capacity) :
    bytes c p t i = bytes c p s i := by
  have inside := payloadInside e (payloadSpan e i hi)
  have away := fun v hv => Ne.symm (e.frameProtected c.buffer (by simp) v hv _ inside)
  unfold bytes
  apply congrArg UInt8.ofBitVec
  let a := c.payload + BitVec.ofNat 64 i
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [h.saved.outside _ away]

theorem projectedByte (e : Entry c p s) (m : Machine) {i : Nat} (hi : i < capacity) :
    memoryView (projection c p) m (c.payload.toNat + i) = bytes c p m i := by
  have fit := payloadFit e
  rw [← addr_offset_nat (a := c.payload) (i := i) (by omega), memoryView_address,
    projectView (payloadSpan e _ hi)]
  rfl

theorem copied (e : Entry c p s) (valid : accepts c.length c.count) (h : Ready c p s t)
    (frame : Copy.RISCV64.Frame p c.output t u)
    (result : u.mem = (Copy.RISCV64.callMachine p c.copyJob (c.slot 6) c.payload t).mem) :
    ∀ i < capacity, bytes c p u i = payload (bytes c p s) c.length c.count i := by
  intro i hi
  have fit := payloadFit e
  have bound := valid.2
  simp only [payload, valid.1, valid.2, true_and]
  by_cases active : i < c.length - c.count
  · rw [if_pos active]
    have source := fromNat e valid (by omega)
    have amount := amountNat valid
    have hs := inputSpan e valid
    have hd := outputSpan valid (destinationSpan e valid)
    have m := projectMachine (p := p) (t := t) (count := c.amount) hs hd
    simp only [Copy.RISCV64.callMachine, Copy.RISCV64.callMachinePlan, plan valid] at result
    rw [← m] at result
    have changeMem := Copy.RISCV64.memoryView_congr (p := projection c p) result
    have cont : ∀ a, Span c.payloadRegion a 8 → ∀ j < 8,
        (projection c p).physical (a + BitVec.ofNat 64 j) =
          (projection c p).physical a + BitVec.ofNat 64 j := by
      intro a span j hj
      have ha : c.payloadRegion.Contains a := by simpa using span 0 (by decide)
      rw [projectPhysical (span j hj), projectPhysical ha, e.contiguous a (.inr span) j hj]
    have snap := Copy.RISCV64.payloadSnapshot (src := c.fromByte) (count := c.amount) (s := t)
      (projectIsolated e) hd (by omega) (by omega) (.inl (by omega)) cont
    have hit : Copy.Within c.payload.toNat c.amount.toNat (c.payload.toNat + i) := by
      unfold Copy.Within
      omega
    have srcFit : c.count + i < capacity := by omega
    rw [← projectedByte e u hi, changeMem, snap, Copy.reference, if_pos hit, source,
      Nat.add_sub_cancel_left, Nat.add_assoc, projectedByte e t srcFit, beforeBytes e h srcFit]
  · rw [if_neg active, ← beforeBytes e h hi]
    unfold bytes
    apply congrArg UInt8.ofBitVec
    apply frame.view_outside
    intro b hb same
    have eq := e.injective c.buffer (by simp) _ _ (payloadInside e (outputInside valid hb))
      (payloadInside e (payloadSpan e i hi)) same
    have lt : b.toNat < c.payload.toNat + (c.length - c.count) := hb.2
    rw [eq, addr_offset_nat (by omega)] at lt
    omega

end Libp2p.OutDrop.RISCV64
