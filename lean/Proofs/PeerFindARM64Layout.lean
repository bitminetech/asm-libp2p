import Proofs.PeerFindARM64Setup
import Models.PeerFindARM64Contract

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

theorem pop_below (sp : Address) : below sp + 16#64 = sp := by
  rw [below, BitVec.add_assoc]
  exact BitVec.add_zero sp

theorem upper_away {p sp : Address} {n : Nat} (h : Disjoint p n (below sp) 176) :
    Disjoint p n sp 152 := by
  intro a ha hb
  exact h a ha (subspan (offset := 16) (size := 152) (by decide)
    (by rw [show BitVec.ofNat 64 16 = 16#64 from rfl, pop_below]; exact hb))

theorem lower_away {p sp : Address} {n : Nat} (h : Disjoint p n (below sp) 176) :
    Disjoint p n (below sp) 16 := by
  rintro a ha ⟨i,hi,eq⟩
  exact h a ha ⟨i,by omega,eq⟩

theorem stack_parts (sp : Address) :
    Disjoint (sp + 96#64) 48 (below sp) 16 ∧
    Disjoint (sp + 144#64) 8 (below sp) 16 ∧
    Disjoint (sp + 96#64) 48 (sp + 144#64) 8 := by
  have split : Disjoint (below sp) 16 sp 160 := by
    simpa only [pop_below] using MplexHeader.partition (base := below sp)
      (left := 16) (right := 160) (by decide)
  refine ⟨fun a ha hb => split a hb (subspan (offset := 96) (by decide) ha),
    fun a ha hb => split a hb (subspan (offset := 144) (by decide) ha), ?_⟩
  have eq : sp + 96#64 + 48#64 = sp + 144#64 := by rw [BitVec.add_assoc]; rfl
  rw [← eq]
  exact MplexHeader.partition (left := 48) (right := 8) (by decide)

theorem in_span {p a : Address} {n : Nat} (h : Region.Contains ⟨p,n⟩ a) :
    Span p n a := by
  change p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n at h
  refine ⟨a.toNat - p.toNat, by omega, ?_⟩
  conv => rhs; lhs; rw [show p = BitVec.ofNat 64 p.toNat by simp]
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le h.1]
  simp

theorem id_result_apart {sp p : Address} {m : Memory} (id : IDGrant sp p m) :
    Region.Disjoint ⟨sp + 144#64,8⟩ ⟨p,48⟩ :=
  fun a ha hb => upper_away id.separate a (in_span hb)
    (subspan (offset := 144) (size := 8) (by decide) (in_span ha))

private theorem unequal_offsets (base : Address) (a b : Nat) (ne : a ≠ b)
    (ha : a < 2^64) (hb : b < 2^64) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro eq
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact ne h

theorem call_links (base : Address) :
    (∀ i, resume base ≠ ByteComparison.ARM64.pcAt (compareAt base) i) ∧
    (∀ i, resume base ≠ ByteEquality.ARM64.pcAt (ByteComparison.ARM64.callee (compareAt base)) i) ∧
    (∀ i, ByteComparison.ARM64.continuation (compareAt base) ≠
      ByteEquality.ARM64.pcAt (ByteComparison.ARM64.callee (compareAt base)) i) := by
  have a : resume base = compareAt base + 31056#64 := by
    change base + 128#64 = base - 30928#64 + 31056#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have b : compareAt base = ByteComparison.ARM64.callee (compareAt base) + 144#64 :=
    (BitVec.sub_add_cancel _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [a]
    have h : i.val < 23 := i.isLt
    exact unequal_offsets _ 31056 (4*i.val) (by omega) (by decide) (by omega)
  · intro i
    rw [a]
    conv => lhs; rw [b, BitVec.add_assoc]
    have h : i.val < 36 := i.isLt
    exact unequal_offsets _ 31200 (4*i.val) (by omega) (by decide) (by omega)
  · intro i
    change compareAt base + 84#64 ≠ _
    conv => lhs; rw [b, BitVec.add_assoc]
    have h : i.val < 36 := i.isLt
    exact unequal_offsets _ 228 (4*i.val) (by omega) (by decide) (by omega)

theorem leaf_separation {base sp : Address} {m : Memory} (c : CodeGrant base sp m) :
    ByteEquality.ARM64.OutputSeparated (ByteComparison.ARM64.callee (compareAt base))
      (sp + 144#64) := by
  intro site j i hi eq
  have h : site.val < 36 := site.isLt
  exact upper_away c.equalityAway _ (subspan (offset := 4*site.val) (size := 4)
    (by omega) ⟨j.val,j.isLt,rfl⟩)
    (subspan (offset := 144) (size := 8) (by decide) ⟨i,hi,eq⟩)

end Libp2p.PeerFind.ARM64
