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

def Call.amount (c : Call) : Address := BitVec.ofNat 64 (c.length - c.count)
def Call.fromByte (c : Call) : Address := c.payload + c.countWord

theorem amountNat (valid : accepts c.length c.count) : c.amount.toNat = c.length - c.count := by
  rw [Call.amount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h : c.length ≤ 768 := valid.2
  omega

theorem plan (valid : accepts c.length c.count) :
    Copy.wordPlan c.copyJob (c.slot 6) c.payload = (0, some (c.fromByte, c.payload, c.amount)) := by
  have size : c.amount.toNat = c.length - c.count := amountNat valid
  have bound : c.length ≤ 768 := valid.2
  have count : c.countWord.toNat ≤ c.length := valid.1
  have right : Copy.machineRoom c.countWord c.amount 768 = true := by
    have order : c.countWord ≤ 768#64 := show c.countWord.toNat ≤ 768 from by omega
    simp only [Copy.machineRoom, Bool.and_eq_true, decide_eq_true_eq, size]
    rw [BitVec.toNat_sub_of_le (show c.countWord ≤ (768 : BitVec 64) from order)]
    change c.countWord.toNat ≤ 768 ∧ c.length - c.countWord.toNat ≤ 768 - c.countWord.toNat
    omega
  have left : Copy.machineRoom 0 c.amount 768 = true := by
    simp only [Copy.machineRoom, Bool.and_eq_true, decide_eq_true_eq, size, BitVec.sub_zero]
    change 0 ≤ 768 ∧ c.length - c.count ≤ 768
    omega
  have forward : Copy.machineForwardSafe c.countWord 0 c.amount = true := by
    simp [Copy.machineForwardSafe]
  change Copy.wordPlan ⟨1, 0, 768, c.countWord, 0, c.amount⟩ _ _ = _
  unfold Copy.wordPlan
  simp only [left, right, forward]
  simp [Call.fromByte]

theorem payloadFit (e : Entry c p s) : c.payload.toNat + capacity ≤ 2^64 := by
  rw [payloadNat e, Nat.add_assoc]
  exact e.bufferValid

theorem fromNat (e : Entry c p s) (valid : accepts c.length c.count)
    (nonempty : c.count < c.length) :
    c.fromByte.toNat = c.payload.toNat + c.count := by
  have fit := payloadFit e
  have count := Nat.lt_of_lt_of_le nonempty valid.2
  rw [Call.fromByte, BitVec.toNat_add]
  have strict : c.payload.toNat + c.count < 2^64 := by
    rw [payloadNat e] at fit ⊢
    unfold capacity at fit count
    omega
  exact Nat.mod_eq_of_lt strict

theorem inputSpan (e : Entry c p s) (valid : accepts c.length c.count) :
    Span c.payloadRegion c.fromByte c.amount.toNat := by
  intro i hi
  have fit := payloadFit e
  have bound := valid.2
  rw [amountNat valid] at hi
  have src := fromNat e valid (by omega)
  change c.payload.toNat ≤ _ ∧ _ < c.payload.toNat + capacity
  rw [addr_offset_nat (by omega)]
  constructor <;> omega

theorem destinationSpan (e : Entry c p s) (valid : accepts c.length c.count) :
    Span c.output c.payload c.amount.toNat := by
  have bound := valid.2
  have fit := payloadFit e
  intro i hi
  rw [amountNat valid] at hi
  exact region_contains_offset c.output (by change c.payload.toNat + (c.length - c.count) ≤ 2^64; omega) _ hi

end Libp2p.OutDrop.RISCV64
