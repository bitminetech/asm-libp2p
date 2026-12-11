import Proofs.CopyRISCV64ByteLoop

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchWord patchWord_mem_congr)

def wordBody : List Index := [27, 28, 29, 30, 31, 32, 33]

def copyWords (p : Placement) : Nat → Address → Address → Machine → Machine
  | 0, _, _, t => t
  | n + 1, src, dst, t =>
    copyWords p n (src + 8#64) (dst + 8#64)
      (patchWord t (p.physical dst) (extend_value false (mappedBytes (p.view t) src 8)))

theorem copyWords_mem {p : Placement} (n : Nat) (src dst : Address) {s t : Machine}
    (same : s.mem = t.mem) : (copyWords p n src dst s).mem = (copyWords p n src dst t).mem := by
  induction n generalizing src dst s t with
  | zero => exact same
  | succ n ih =>
    simp only [copyWords]
    apply ih
    have view : p.view s = p.view t := by unfold Placement.view; rw [same]
    rw [view]
    exact patchWord_mem_congr s t _ _ same

theorem wordCount_sub (n : Nat) :
    BitVec.ofNat 64 (n + 8) + (-8 : Word) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  change BitVec.ofNat 64 n + (8#64 + (-8#64)) = _
  rw [show (8#64 + (-8#64)) = 0#64 by rfl, BitVec.add_zero]

theorem addWord_aligned {a : Address} (aligned : a.toNat % 8 = 0) :
    (a + 8#64).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  have h : (8#64).toNat = 8 := rfl
  rw [h, Nat.add_mod, aligned]

theorem Frame.words {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {n rest : Nat}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 27))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (remaining : GPR.count.get t = some (BitVec.ofNat 64 (8 * n + rest)))
    (threshold : GPR.scratch.get t = some 8) (bound : 8 * n + rest < 2^64) (small : rest < 8)
    (srcAligned : src.toNat % 8 = 0) (dstAligned : dst.toNat % 8 = 0)
    (srcInput : ∀ i < n, ∃ r ∈ inputs, Span r (src + BitVec.ofNat 64 (8 * i)) 8)
    (dstOutput : ∀ i < n, Span output (dst + BitVec.ofNat 64 (8 * i)) 8) :
    ∃ u, LocalAccess p base inputs output ((List.replicate n wordBody).flatten ++ [27]) (copyAccesses 8 n src dst) t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 34) ∧ u.mem = (copyWords p n src dst t).mem ∧
      GPR.source.get u = some (src + BitVec.ofNat 64 (8 * n)) ∧
      GPR.dest.get u = some (dst + BitVec.ofNat 64 (8 * n)) ∧
      GPR.count.get u = some (BitVec.ofNat 64 rest) := by
  induction n generalizing t src dst with
  | zero =>
    have count : GPR.count.get t = some (BitVec.ofNat 64 rest) := by simpa using remaining
    have low : (BitVec.ofNat 64 rest).toNat < (8 : Word).toNat := by
      change rest % 2^64 < 8
      rwa [Nat.mod_eq_of_lt (by omega)]
    obtain ⟨u, stop, stable, next, mem, kept⟩ := frame.stopWord boundary code pc count threshold low
    have trace := stop.accessFree (by
      intro i hit
      simp only [List.mem_singleton] at hit
      subst i
      trivial)
    refine ⟨u, trace, stable, next, mem, ?_, ?_, (kept _).trans count⟩
    · simpa using (kept _).trans source
    · simpa using (kept _).trans destination
  | succ n ih =>
    have src0 : ∃ r ∈ inputs, Span r src 8 := by simpa using srcInput 0 (Nat.zero_lt_succ n)
    have dst0 : Span output dst 8 := by simpa using dstOutput 0 (Nat.zero_lt_succ n)
    have ready : ¬(BitVec.ofNat 64 (8 * (n + 1) + rest)).toNat < (8 : Word).toNat := by
      change ¬(8 * (n + 1) + rest) % (2^64) < 8
      rw [Nat.mod_eq_of_lt bound]
      omega
    obtain ⟨mid, one, frameMid, pcMid, memMid, srcMid, dstMid, countMid, thresholdMid⟩ :=
      frame.iterationWord boundary code pc source destination remaining threshold ready src0 dst0 srcAligned dstAligned
    have countEq : GPR.count.get mid = some (BitVec.ofNat 64 (8 * n + rest)) := by
      rw [countMid, show 8 * (n + 1) + rest = 8 * n + rest + 8 by omega, wordCount_sub]
    have sources (i : Nat) (hi : i < n) :
        ∃ r ∈ inputs, Span r (src + 8#64 + BitVec.ofNat 64 (8 * i)) 8 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (show 8 + 8 * i = 8 * (i + 1) by omega) ▸ srcInput (i + 1) (by omega)
    have destinations (i : Nat) (hi : i < n) : Span output (dst + 8#64 + BitVec.ofNat 64 (8 * i)) 8 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (show 8 + 8 * i = 8 * (i + 1) by omega) ▸ dstOutput (i + 1) (by omega)
    obtain ⟨u, more, finalFrame, next, finalMem, finalSrc, finalDst, finalCount⟩ :=
      ih frameMid pcMid srcMid dstMid countEq thresholdMid (by omega)
        (addWord_aligned srcAligned) (addWord_aligned dstAligned) sources destinations
    refine ⟨u, ?_, finalFrame, next, finalMem.trans (copyWords_mem n _ _ memMid), ?_, ?_, finalCount⟩
    · have log := one.append more
      exact List.append_assoc wordBody _ [27] ▸ log
    · rw [finalSrc]
      change some (src + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * n)) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * n = 8 * (n + 1) by omega]
    · rw [finalDst]
      change some (dst + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * n)) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * n = 8 * (n + 1) by omega]

end Libp2p.Copy.RISCV64
