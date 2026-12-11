import Proofs.CopyRISCV64Payload

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte)

def byteBody : List Index := [34, 35, 36, 37, 38, 39, 40]

def copyAccesses (width : Nat) : Nat → Address → Address → List DataAccess
  | 0, _, _ => []
  | n + 1, src, dst => ⟨src, width, false⟩ :: ⟨dst, width, true⟩ ::
    copyAccesses width n (src + BitVec.ofNat 64 width) (dst + BitVec.ofNat 64 width)

def copyBytes (p : Placement) : Nat → Address → Address → Machine → Machine
  | 0, _, _, t => t
  | n + 1, src, dst, t =>
    copyBytes p n (src + 1#64) (dst + 1#64) (patchByte t (p.physical dst) ((p.view t).byteAt src))

theorem copyBytes_mem {p : Placement} (n : Nat) (src dst : Address) {s t : Machine}
    (same : s.mem = t.mem) : (copyBytes p n src dst s).mem = (copyBytes p n src dst t).mem := by
  induction n generalizing src dst s t with
  | zero => exact same
  | succ n ih =>
    simp only [copyBytes]
    apply ih
    have view : p.view s = p.view t := by unfold Placement.view; rw [same]
    change s.mem.insert (p.physical dst).toNat ((p.view s).byteAt src) =
      t.mem.insert (p.physical dst).toNat ((p.view t).byteAt src)
    rw [view, same]

theorem countSucc_nonzero {n : Nat} (bound : n + 1 < 2^64) :
    BitVec.ofNat 64 (n + 1) ≠ 0 := by
  intro zero
  have eq := congrArg BitVec.toNat zero
  change (BitVec.ofNat 64 (n + 1)).toNat = 0 at eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at eq
  omega

theorem countSucc_sub (n : Nat) : BitVec.ofNat 64 (n + 1) + (-1 : Word) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  change BitVec.ofNat 64 n + (1#64 + (-1#64)) = _
  rw [show (1#64 + (-1#64)) = 0#64 by rfl, BitVec.add_zero]

theorem Frame.bytes {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {n : Nat}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 34))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (remaining : GPR.count.get t = some (BitVec.ofNat 64 n)) (bound : n < 2^64)
    (srcInput : ∀ i < n, ∃ r ∈ inputs, Span r (src + BitVec.ofNat 64 i) 1)
    (dstOutput : ∀ i < n, output.Contains (dst + BitVec.ofNat 64 i)) :
    ∃ u, LocalAccess p base inputs output ((List.replicate n byteBody).flatten ++ [34]) (copyAccesses 1 n src dst) t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 41) ∧ u.mem = (copyBytes p n src dst t).mem := by
  induction n generalizing t src dst with
  | zero =>
    obtain ⟨u, done, stable, next, mem, _⟩ := frame.stopByte boundary code pc remaining
    have trace := done.accessFree (by
      intro i hit
      simp only [List.mem_singleton] at hit
      subst i
      trivial)
    exact ⟨u, trace, stable, next, mem⟩
  | succ n ih =>
    have src0 : ∃ r ∈ inputs, Span r src 1 := by
      simpa only [BitVec.add_zero] using srcInput 0 (Nat.zero_lt_succ n)
    have dst0 : output.Contains dst := by
      simpa only [BitVec.add_zero] using dstOutput 0 (Nat.zero_lt_succ n)
    obtain ⟨mid, one, frameMid, pcMid, memMid, srcMid, dstMid, countMid⟩ :=
      frame.iterationByte boundary code pc source destination remaining (countSucc_nonzero bound) src0 dst0
    have countEq : GPR.count.get mid = some (BitVec.ofNat 64 n) := by
      rw [countMid, countSucc_sub]
    have sources (i : Nat) (hi : i < n) : ∃ r ∈ inputs, Span r (src + 1#64 + BitVec.ofNat 64 i) 1 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact srcInput (1 + i) (by omega)
    have destinations (i : Nat) (hi : i < n) : output.Contains (dst + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact dstOutput (1 + i) (by omega)
    obtain ⟨u, rest, finalFrame, endPC, finalMem⟩ :=
      ih frameMid pcMid srcMid dstMid countEq (by omega) sources destinations
    refine ⟨u, ?_, finalFrame, endPC, ?_⟩
    · have log := one.append rest
      exact List.append_assoc byteBody _ [34] ▸ log
    · rw [byteValue] at memMid
      exact finalMem.trans (copyBytes_mem n _ _ memMid)

end Libp2p.Copy.RISCV64
