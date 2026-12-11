import Proofs.CopyRISCV64Call

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte patchWord)

def memoryView (p : Placement) (t : Machine) : Memory := fun a =>
  if a < 2^64 then UInt8.ofBitVec ((p.view t).byteAt (BitVec.ofNat 64 a)) else 0

def IsolatedWrites (p : Placement) (output : Region) : Prop :=
  ∀ a b, output.Contains a → p.physical a = p.physical b → a = b

theorem memoryView_congr {p : Placement} {s t : Machine} (same : s.mem = t.mem) :
    memoryView p s = memoryView p t := by unfold memoryView Placement.view; rw [same]

theorem memoryView_address {p : Placement} {s : Machine} (a : Address) :
    memoryView p s a.toNat = UInt8.ofBitVec ((p.view s).byteAt a) := by
  simp only [memoryView, if_pos a.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem addr_offset_nat {a : Address} {i : Nat} (fit : a.toNat + i < 2^64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt fit]

theorem addr_ofNat_add (a : Address) (i : Nat) :
    BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem byteSnapshot {p : Placement} {s : Machine} {src dst : Address} {output : Region}
    (isolated : IsolatedWrites p output) (inside : output.Contains dst) :
    memoryView p (patchByte s (p.physical dst) ((p.view s).byteAt src)) =
      reference (memoryView p s) src.toNat dst.toNat 1 := by
  funext a
  by_cases addr : a = dst.toNat
  · subst a
    rw [memoryView_address, reference, if_pos (by unfold Within; omega)]
    simp only [Nat.sub_self, Nat.add_zero]
    rw [memoryView_address]
    exact congrArg UInt8.ofBitVec (p.view_insert_same s dst _)
  · have outside : ¬Within dst.toNat 1 a := by
      unfold Within
      omega
    rw [reference, if_neg outside]
    by_cases fit : a < 2^64
    · let query := BitVec.ofNat 64 a
      have distinct : p.physical dst ≠ p.physical query := by
        intro eq
        have same := congrArg BitVec.toNat (isolated dst query inside eq)
        exact addr ((Nat.mod_eq_of_lt fit).symm.trans same.symm)
      simp only [memoryView, if_pos fit]
      exact congrArg UInt8.ofBitVec (p.view_insert_other s dst query _ distinct)
    · simp only [memoryView, if_neg fit]

theorem wordSnapshot {p : Placement} {s : Machine} {src dst : Address} {output : Region}
    (isolated : IsolatedWrites p output) (inside : Span output dst 8)
    (sourceFit : src.toNat + 8 ≤ 2^64) (destFit : dst.toNat + 8 ≤ 2^64)
    (contiguous : ∀ i < 8, p.physical (dst + BitVec.ofNat 64 i) = p.physical dst + BitVec.ofNat 64 i) :
    memoryView p (patchWord s (p.physical dst) (extend_value false (mappedBytes (p.view s) src 8))) =
      reference (memoryView p s) src.toNat dst.toNat 8 := by
  funext a
  by_cases hit : Within dst.toNat 8 a
  · let i : Fin 8 := ⟨a - dst.toNat, by unfold Within at hit; omega⟩
    have eq : a = (dst + BitVec.ofNat 64 i.val).toNat := by
      rw [addr_offset_nat (by omega)]
      change a = dst.toNat + (a - dst.toNat)
      unfold Within at hit
      omega
    rw [reference, if_pos hit, eq, memoryView_address]
    have source : src.toNat + ((dst + BitVec.ofNat 64 i.val).toNat - dst.toNat) =
        (src + BitVec.ofNat 64 i.val).toNat := by
      rw [addr_offset_nat (by omega), addr_offset_nat (by omega)]
      omega
    rw [source, memoryView_address]
    exact congrArg UInt8.ofBitVec (virtualWordLane p s src dst i (contiguous _ i.isLt))
  · rw [reference, if_neg hit]
    by_cases fit : a < 2^64
    · let query := BitVec.ofNat 64 a
      have apart (i : Nat) (hi : i < 8) : p.physical dst + BitVec.ofNat 64 i ≠ p.physical query := by
        rw [← contiguous i hi]
        intro same
        have addresses := congrArg BitVec.toNat (isolated _ _ (inside i hi) same)
        rw [addr_offset_nat (by omega)] at addresses
        change dst.toNat + i = a % 2^64 at addresses
        rw [Nat.mod_eq_of_lt fit] at addresses
        exact hit (by unfold Within; omega)
      simp only [memoryView, if_pos fit]
      exact congrArg UInt8.ofBitVec (virtualWordOutside p s src dst query apart)
    · simp only [memoryView, if_neg fit]

end Libp2p.Copy.RISCV64
