import Proofs.CopyRISCV64Reference
import Proofs.OutDropRISCV64CopyBoundary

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

/-- Project RAM to the buffer for the pure snapshot lemma. Outside addresses
    map to the length field, disjoint from all payload bytes. -/
def projection (c : Call) (p : Placement) : Placement := by
  classical
  exact {p with physical := fun a => if c.payloadRegion.Contains a then p.physical a else p.physical c.state}

theorem projectPhysical {a : Address} (inside : c.payloadRegion.Contains a) :
    (projection c p).physical a = p.physical a := by
  classical
  simp [projection, inside]

theorem projectView {a : Address} (inside : c.payloadRegion.Contains a) :
    ((projection c p).view s).byteAt a = (p.view s).byteAt a := by
  simp only [Placement.view, projectPhysical inside]

theorem projectIsolated (e : Entry c p s) : Copy.RISCV64.IsolatedWrites (projection c p) c.payloadRegion := by
  intro a b ha eq
  rw [projectPhysical ha] at eq
  have inj := e.injective c.buffer (by simp) a
  by_cases hb : c.payloadRegion.Contains b
  · rw [projectPhysical hb] at eq
    exact inj _ (payloadInside e ha) (payloadInside e hb) eq
  · classical
    simp only [projection, if_neg hb] at eq
    have h0 : c.buffer.Contains c.state := by
      simpa using spanHeader e.bufferValid 0 (by decide)
    have equal := inj _ (payloadInside e ha) h0 eq
    have ge : c.payload.toNat ≤ a.toNat := ha.1
    rw [payloadNat e, equal] at ge
    omega

theorem projectWords {src dst : Address} {n : Nat}
    (hs : Span c.payloadRegion src (8*n)) (hd : Span c.payloadRegion dst (8*n)) :
    copyWords (projection c p) n src dst t = copyWords p n src dst t := by
  induction n generalizing src dst t with
  | zero => rfl
  | succ n ih =>
    have mapped : mappedBytes ((projection c p).view t) src 8 = mappedBytes (p.view t) src 8 :=
      MplexHeader.RISCV64.mapped_equal _ (fun j hj => projectView (hs j (by omega)))
    have phys : (projection c p).physical dst = p.physical dst :=
      projectPhysical (by simpa using hd 0 (by omega))
    rw [copyWords, copyWords, mapped, phys]
    exact ih (span_slice (offset := 8) hs (by omega)) (span_slice (offset := 8) hd (by omega))

theorem projectBytes {src dst : Address} {n : Nat}
    (hs : Span c.payloadRegion src n) (hd : Span c.payloadRegion dst n) :
    copyBytes (projection c p) n src dst t = copyBytes p n src dst t := by
  induction n generalizing src dst t with
  | zero => rfl
  | succ n ih =>
    have hs0 : c.payloadRegion.Contains src := by simpa using hs 0 (by omega)
    have hd0 : c.payloadRegion.Contains dst := by simpa using hd 0 (by omega)
    rw [copyBytes, copyBytes, projectPhysical hd0, projectView hs0]
    exact ih (span_slice (offset := 1) hs (by omega)) (span_slice (offset := 1) hd (by omega))

theorem projectMachine {src dst count : Address}
    (hs : Span c.payloadRegion src count.toNat) (hd : Span c.payloadRegion dst count.toNat) :
    payloadMachine (projection c p) src dst count t = payloadMachine p src dst count t := by
  let n := Copy.wideCount (Copy.RISCV64.wide src dst) count.toNat
  have fit : 8*n ≤ count.toNat := by
    unfold n Copy.wideCount
    split <;> omega
  have clip (a : Address) (h : Span c.payloadRegion a count.toNat) : Span c.payloadRegion a (8*n) :=
    fun i hi => h i (Nat.lt_of_lt_of_le hi fit)
  unfold payloadMachine
  dsimp only
  rw [projectWords (clip _ hs) (clip _ hd)]
  exact projectBytes (span_slice (offset := 8*n) hs (by omega)) (span_slice (offset := 8*n) hd (by omega))

end Libp2p.OutDrop.RISCV64
