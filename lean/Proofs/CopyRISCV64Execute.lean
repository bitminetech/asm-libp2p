import Proofs.CopyRISCV64Validate
import Proofs.CopyRISCV64WordLoop

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem alignmentMask_zero {src dst : Word} (h : alignmentMask src dst = 0) :
    src.toNat % 8 = 0 ∧ dst.toNat % 8 = 0 := by
  have masked := congrArg BitVec.toNat h
  simp only [alignmentMask, BitVec.toNat_and, BitVec.toNat_or] at masked
  change (src.toNat ||| dst.toNat) &&& (2^3-1) = 0 at masked
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow] at masked
  rw [← Nat.le_zero, ← Nat.le_zero]
  exact ⟨masked ▸ Nat.left_le_or, masked ▸ Nat.right_le_or⟩

def wide (src dst : Word) : Bool := decide (alignmentMask src dst = 0)

def fullPayloadTrace (src dst count : Word) : List Index :=
  let words := wideCount (wide src dst) count.toNat
  [23, 24, 25] ++
    (if wide src dst then [26] ++ (List.replicate words wordBody).flatten ++ [27] else []) ++
    (List.replicate (count.toNat - 8 * words) byteBody).flatten ++ [34]

def fullPayloadAccess (src dst count : Word) : List DataAccess :=
  let words := wideCount (wide src dst) count.toNat
  copyAccesses 8 words src dst ++
    copyAccesses 1 (count.toNat - 8 * words) (src + BitVec.ofNat 64 (8 * words))
      (dst + BitVec.ofNat 64 (8 * words))

def payloadMachine (p : Placement) (src dst count : Word) (t : Machine) : Machine :=
  let words := wideCount (wide src dst) count.toNat
  copyBytes p (count.toNat - 8 * words) (src + BitVec.ofNat 64 (8 * words))
    (dst + BitVec.ofNat 64 (8 * words)) (copyWords p words src dst t)

theorem span_slice {r : Region} {a : Address} {n : Nat}
    (full : Span r a n) {offset width : Nat} (bound : offset + width ≤ n) :
    Span r (a + BitVec.ofNat 64 offset) width := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact full (offset + i) (by omega)

theorem span_member {r : Region} {a : Address} {n i : Nat}
    (full : Span r a n) (inside : i < n) : r.Contains (a + BitVec.ofNat 64 i) :=
  full i inside

theorem Frame.payload {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {src dst count : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 23))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (remaining : GPR.count.get t = some count)
    (readable : ∃ r ∈ inputs, Span r src count.toNat)
    (writable : Span output dst count.toNat) :
    ∃ u, LocalAccess p base inputs output (fullPayloadTrace src dst count) (fullPayloadAccess src dst count) t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 41) ∧ u.mem = (payloadMachine p src dst count t).mem := by
  obtain ⟨a, tested, fa, pca, ma, kept⟩ := alignmentCheck boundary code frame pc source destination
  have logged := tested.accessFree (by
    intro i hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> trivial)
  have sa := (kept .source (by decide)).trans source
  have da := (kept .dest (by decide)).trans destination
  have ca := (kept .count (by decide)).trans remaining
  obtain ⟨input, member, span⟩ := readable
  have countBits : BitVec.ofNat 64 count.toNat = count := BitVec.ofNat_toNat 64 count
  by_cases aligned : alignmentMask src dst = 0
  · have yesWide : wide src dst = true := decide_eq_true aligned
    rw [if_neg (not_not_intro aligned)] at pca
    obtain ⟨b, start, fb, pcb, mb, threshold, keepB⟩ := fa.startWord boundary code pca
    let words := count.toNat / 8
    let tail := count.toNat % 8
    have length : 8 * words + tail = count.toNat := by
      exact Nat.div_add_mod count.toNat 8
    have cb : GPR.count.get b = some (BitVec.ofNat 64 (8 * words + tail)) := by
      rw [length, countBits]
      exact (keepB .count (by decide)).trans ca
    have srcWords (i : Nat) (hi : i < words) : ∃ r ∈ inputs, Span r (src + BitVec.ofNat 64 (8 * i)) 8 :=
      ⟨input, member, span_slice span (by omega)⟩
    have dstWords (i : Nat) (hi : i < words) : Span output (dst + BitVec.ofNat 64 (8 * i)) 8 :=
      span_slice writable (by omega)
    have al := alignmentMask_zero aligned
    obtain ⟨c, copied, fc, pcc, mc, sc, dc, cc⟩ := fb.words boundary code pcb
      ((keepB .source (by decide)).trans sa) ((keepB .dest (by decide)).trans da)
      cb threshold (length ▸ count.isLt) (Nat.mod_lt _ (by decide)) al.1 al.2 srcWords dstWords
    have srcTail (i : Nat) (hi : i < tail) :
        ∃ r ∈ inputs, Span r (src + BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 i) 1 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨input, member, span_slice span (by omega)⟩
    have dstTail (i : Nat) (hi : i < tail) :
        output.Contains (dst + BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact span_member writable (by omega)
    obtain ⟨u, last, stable, pcU, mem⟩ :=
      fc.bytes boundary code pcc sc dc cc (by omega) srcTail dstTail
    have tailEq : count.toNat - 8 * words = tail := by omega
    refine ⟨u, ?_, stable, pcU, ?_⟩
    · have started := start.accessFree (by
        intro i hit
        simp only [List.mem_singleton] at hit
        subst i
        trivial)
      simpa only [fullPayloadTrace, fullPayloadAccess, yesWide, wideCount, if_true,
        ← show words = count.toNat / 8 from rfl, tailEq, List.append_assoc, List.nil_append]
        using ((logged.append started).append copied).append last
    · have folded := (copyWords_mem (p := p) words src dst (mb.trans ma))
      have exactMem := mem.trans (copyBytes_mem (p := p) tail _ _ (mc.trans folded))
      simpa only [payloadMachine, yesWide, wideCount, if_true, ← show words = count.toNat / 8 from rfl,
        tailEq] using exactMem
  · have noWide : wide src dst = false := decide_eq_false aligned
    rw [if_pos aligned] at pca
    have srcBytes (i : Nat) (hi : i < count.toNat) : ∃ r ∈ inputs, Span r (src + BitVec.ofNat 64 i) 1 :=
      ⟨input, member, span_slice span (by omega)⟩
    obtain ⟨u, copied, stable, pcU, mem⟩ :=
      fa.bytes boundary code pca sa da (countBits.symm ▸ ca) count.isLt srcBytes
        (fun i hi => span_member writable hi)
    refine ⟨u, ?_, stable, pcU, ?_⟩
    · simpa only [fullPayloadTrace, fullPayloadAccess, noWide, wideCount, Bool.false_eq_true, if_false,
        Nat.mul_zero, Nat.sub_zero, List.append_nil, List.append_assoc,
        show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, copyAccesses, List.nil_append]
        using logged.append copied
    · simpa only [payloadMachine, noWide, wideCount, Bool.false_eq_true, if_false,
        Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, copyWords]
        using mem.trans (copyBytes_mem count.toNat src dst ma)

end Libp2p.Copy.RISCV64
