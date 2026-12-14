import Proofs.MsIsRISCV64Memory

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset)

theorem subPart {r : Region} (valid : r.Valid) (offset bytes : Nat)
    (fit : offset + bytes ≤ r.size) :
    let inner : Region := ⟨r.base + BitVec.ofNat 64 offset, bytes⟩
    inner.Valid ∧ (∀ a, inner.Contains a → r.Contains a) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  by_cases zero : bytes = 0
  · refine ⟨?_, ?_⟩
    · subst bytes
      change (r.base + BitVec.ofNat 64 offset).toNat + 0 ≤ 2 ^ 64
      have := (r.base + BitVec.ofNat 64 offset).isLt
      omega
    · intro a h
      change _ ≤ a.toNat ∧ a.toNat < _ + bytes at h
      omega
  · have start : (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : r.base.toNat + offset < 2^64)]
    refine ⟨?_, ?_⟩
    · change (r.base + BitVec.ofNat 64 offset).toNat + bytes ≤ 2 ^ 64
      rw [start]
      omega
    · intro a inside
      change (r.base + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
        a.toNat < (r.base + BitVec.ofNat 64 offset).toNat + bytes at inside
      change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size
      rw [start] at inside
      omega

theorem jobStart (c : Call) : c.job = c.frame.base + 16#64 := by
  exact (BitVec.add_zero c.job).symm.trans (stack_index c 2 (by decide))

theorem jobPart {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (n : Nat) (fits : 16+n ≤ 80) :
    (⟨c.job,n⟩ : Region).Valid ∧
      ∀ a, (⟨c.job,n⟩ : Region).Contains a → c.frame.Contains a := by
  rw [jobStart]
  exact subPart (frame_valid e) 16 n fits

theorem leftPart {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    c.leftRegion.Valid ∧ ∀ a, c.leftRegion.Contains a → c.recordRegion.Contains a :=
  subPart (e.valid c.recordRegion (by simp [Call.protected, Call.inputs])) 24 136 (show 24 + 136 ≤ 160 by decide)

theorem comparatorStack (c : Call) :
    ByteComparison.RISCV64.stackRegion c.job = ⟨c.frame.base,16⟩ := by
  unfold ByteComparison.RISCV64.stackRegion Call.job Call.frame Call.stackBase
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem comparatorLink (c : Call) : ByteComparison.RISCV64.linkSlot c.job = c.slot 1 := by
  unfold ByteComparison.RISCV64.linkSlot Call.job Call.slot Call.stackBase
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem nestedPart {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    (ByteComparison.RISCV64.stackRegion c.job).Valid ∧
      ∀ a, (ByteComparison.RISCV64.stackRegion c.job).Contains a → c.frame.Contains a := by
  rw [comparatorStack]
  simpa only [BitVec.add_zero] using subPart (frame_valid e) 0 16 (show 0 + 16 ≤ 80 by decide)

theorem nestedSlotSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    Span (ByteComparison.RISCV64.stackRegion c.job) (ByteComparison.RISCV64.linkSlot c.job) 8 := by
  rw [comparatorLink, comparatorStack]
  intro i hi
  change (⟨c.frame.base,16⟩ : Region).Contains (c.frame.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
  rw [address_offset]
  exact region_contains_offset _ (comparatorStack c ▸ (nestedPart e).1) _ (show 8 + i < 16 by omega)

theorem comparatorStable {p : Placement} {s t u : Machine} (st : Stable p s t)
    (tu : ByteComparison.RISCV64.Stable p t u) : Stable p s u := by
  refine st.trans ⟨?_, tu.tags, tu.effects, tu.cycles, tu.choices, tu.ram⟩
  intro r retained
  apply tu.registers
  cases r <;> simp_all only [volatile, ByteComparison.RISCV64.localRegister,
    ByteEquality.RISCV64.volatile, Bool.true_eq_false]

theorem leafStable {p : Placement} {s t : Machine} (h : ByteEquality.RISCV64.Stable p s t) :
    ByteComparison.RISCV64.Stable p s t := ByteComparison.RISCV64.Stable.leaf h

end Libp2p.MsIs.RISCV64
