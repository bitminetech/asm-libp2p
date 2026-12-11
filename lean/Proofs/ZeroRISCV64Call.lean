import Proofs.ZeroRISCV64Finish
import Proofs.ZeroARM64Reference

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word DataAccess)

def callSites (j : WordJob) : List Index :=
  validationTrace j ++ if valid j then dispatchSites j.offset ++ payloadSites (wide j.offset) j.count.toNat ++ [20,21]
    else [22,23]

def callAccess (j : WordJob) (job dst : Address) : List DataAccess :=
  validationAccess j job ++ if valid j then payloadWrites (wide j.offset) j.count.toNat (dst + j.offset) else []

def resultMemory (p : Placement) (s : Machine) (dst : Address) (j : WordJob) : Machine :=
  if valid j then payloadMem p (wide j.offset) j.count.toNat (dst + j.offset) s else s

theorem entryWordRoom {dst : Address} {j : WordJob} {output : Region}
    (span : Span output (dst + j.offset) j.count.toNat)
    (align : dst.toNat % 8 = 0) (alignedOffset : wide j.offset = true) :
    Writable true output (dst + j.offset) (j.count.toNat / 8) := by
  have offsetMod : j.offset.toNat % 8 = 0 := by
    apply (ARM64.alignmentMask _).mp
    exact of_decide_eq_true alignedOffset
  intro k hk
  have bound : 8 * k + 8 ≤ j.count.toNat := by omega
  have compatible : (dst + j.offset + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    have modulus : 2^64 % 8 = 0 := by decide
    omega
  refine ⟨?_, fun _ => compatible⟩
  intro i hi
  change output.Contains ((dst + j.offset + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span (8 * k + i) (by change i < 8 at hi; omega)

theorem entryByteRoom {dst : Address} {j : WordJob} {output : Region}
    (span : Span output (dst + j.offset) j.count.toNat) (words : Nat) :
    Writable false output (dst + j.offset + BitVec.ofNat 64 (8 * words))
      (j.count.toNat - words * 8) := by
  intro k hk
  refine ⟨?_, fun impossible => by cases impossible⟩
  intro i hi
  change i < 1 at hi
  have zero : i = 0 := by omega
  subst i
  change output.Contains ((dst + j.offset + BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 (1 * k)) + 0#64)
  rw [Nat.one_mul, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span (8 * words + k) (by omega)

set_option maxHeartbeats 2800000 in
theorem call {p : Placement} {base job dst target : Address} {s : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (arg : GPR.descriptor.get s = some job) (state : GPR.source.get s = some dst)
    (align : dst.toNat % 8 = 0) (reads : DescriptorReads inputs job)
    (link : s.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1)
    (range : valid (readJob p s job) = true →
      Span output (dst + (readJob p s job).offset) (readJob p s job).count.toNat) :
    let j := readJob p s job
    ∃ t, LocalAccess p base inputs output (callSites j) (callAccess j job dst) s t ∧
      Frame p output s t ∧ t.regs.get? .PC = some target ∧
      GPR.descriptor.get t = some (if valid j then 0 else 1) ∧ t.mem = (resultMemory p s dst j).mem := by
  let j := readJob p s job
  change ∃ t, LocalAccess p base inputs output (callSites j) (callAccess j job dst) s t ∧
    Frame p output s t ∧ t.regs.get? .PC = some target ∧
    GPR.descriptor.get t = some (if valid j then 0 else 1) ∧ t.mem = (resultMemory p s dst j).mem
  obtain ⟨u, front, frameU, memU, pcU, ptrU, offU, countU⟩ := descriptorPrefix boundary code pc arg state reads
  change u.regs.get? .PC = some (sitePC base (if valid j then 6 else 22)) at pcU
  by_cases good : valid j = true
  · rw [if_pos good] at pcU
    have remain : GPR.sourceOffset.get u = some j.count := countU good
    obtain ⟨v, dispatchPath, frameV, pcV, addrV, countV, memV, limitV⟩ :=
      frameU.dispatch boundary code pcU ptrU offU remain
    have payload : ∃ w, LocalAccess p base inputs output (payloadSites (wide j.offset) j.count.toNat)
        (payloadWrites (wide j.offset) j.count.toNat (dst + j.offset)) v w ∧
        Frame p output s w ∧ w.regs.get? .PC = some (sitePC base 20) ∧
        w.mem = (payloadMem p (wide j.offset) j.count.toNat (dst + j.offset) v).mem := by
      cases h : wide j.offset
      · rw [h] at pcV
        have byte := entryByteRoom (range good) 0
        have room : Writable false output (dst + j.offset) j.count.toNat := by
          simpa only [Nat.mul_zero, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero] using byte
        exact finishBytes frameV boundary code pcV addrV countV room
      · rw [h] at pcV
        exact finishWords frameV boundary code pcV addrV countV (limitV h)
          (entryWordRoom (range good) align h) (entryByteRoom (range good) (j.count.toNat / 8))
    obtain ⟨w, payloadPath, frameW, pcW, memW⟩ := payload
    have linkW : w.regs.get? .x1 = some target := (frameW.stable.1.registers .x1 rfl).trans link
    obtain ⟨t, ret, frameT, pcT, value, memT⟩ := frameW.finish boundary code .success pcW linkW even
    have retPath := ret.accessFree (by
      intro i member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact True.intro)
    have path := front.append (dispatchPath.append (payloadPath.append retPath))
    refine ⟨t, ?_, frameT, pcT, if_pos good ▸ value, ?_⟩
    · simpa only [callSites, callAccess, if_pos good, List.append_nil, List.nil_append, List.append_assoc] using path
    · rw [memT, memW, resultMemory, if_pos good]
      unfold payloadMem
      exact storeMany_mem _ _ _ _ (storeMany_mem _ _ _ _ (memV.trans memU))
  · have stop : u.regs.get? .PC = some (sitePC base 22) := by simpa only [if_neg good] using pcU
    have linkU : u.regs.get? .x1 = some target := (frameU.stable.1.registers .x1 rfl).trans link
    obtain ⟨t, ret, frameT, pcT, value, memT⟩ := frameU.finish boundary code .reject stop linkU even
    have retPath := ret.accessFree (by
      intro i member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact True.intro)
    refine ⟨t, ?_, frameT, pcT, if_neg good ▸ value, ?_⟩
    · simpa only [callSites, callAccess, if_neg good, List.append_nil] using front.append retPath
    · rw [memT, memU, resultMemory, if_neg good]

end Libp2p.Zero.RISCV64
