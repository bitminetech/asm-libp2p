import Proofs.ZeroRISCV64Iteration
import Proofs.Copy

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word DataAccess)

def writes (wide : Bool) : Nat → Address → List DataAccess
  | 0, _ => []
  | n + 1, dst => ⟨dst, width wide, true⟩ ::
      writes wide n (dst + BitVec.ofNat 64 (width wide))

def storeMany (p : Placement) (wide : Bool) : Nat → Address → Machine → Machine
  | 0, _, s => s
  | n + 1, dst, s =>
    storeMany p wide n (dst + BitVec.ofNat 64 (width wide)) (storeMem p wide dst s)

def Writable (wide : Bool) (output : Region) (dst : Address) (n : Nat) : Prop :=
  ∀ k < n, let p := dst + BitVec.ofNat 64 (width wide * k)
    Span output p (width wide) ∧ (wide = true → p.toNat % 8 = 0)

theorem storeMany_mem (p : Placement) (wide : Bool) (n : Nat) (dst : Address)
    {s t : Machine} (same : s.mem = t.mem) :
    (storeMany p wide n dst s).mem = (storeMany p wide n dst t).mem := by
  induction n generalizing dst s t with
  | zero => exact same
  | succ n ih =>
    apply ih
    cases wide
    · change (Libp2p.VarintPut.RISCV64.patchByte s (p.physical dst) 0).mem =
        (Libp2p.VarintPut.RISCV64.patchByte t (p.physical dst) 0).mem
      simp [Libp2p.VarintPut.RISCV64.patchByte, same]
    · change (Libp2p.VarintPut.RISCV64.patchWord s (p.physical dst) 0).mem =
        (Libp2p.VarintPut.RISCV64.patchWord t (p.physical dst) 0).mem
      exact Libp2p.VarintPut.RISCV64.patchWord_mem_congr s t _ _ same

theorem Frame.repeatPass {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {wide : Bool} (n : Nat)
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base (head wide)))
    {remaining : Word} (address : GPR.source.get t = some dst)
    (count : GPR.sourceOffset.get t = some remaining)
    (limit : wide = true → GPR.count.get t = some 8)
    (enough : width wide * n ≤ remaining.toNat) (range : Writable wide output dst n) :
    ∃ u, LocalAccess p base inputs output ((List.replicate n (iteration wide)).flatten) (writes wide n dst) t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some (sitePC base (head wide)) ∧
      u.mem = (storeMany p wide n dst t).mem ∧
      GPR.source.get u = some (dst + BitVec.ofNat 64 (width wide * n)) ∧
      GPR.sourceOffset.get u = some (remaining - BitVec.ofNat 64 (width wide * n)) ∧
      GPR.count.get u = GPR.count.get t := by
  induction n generalizing t dst remaining with
  | zero =>
    refine ⟨t, ⟨.done _, [], .done _, rfl⟩, frame, pc, rfl, ?_, ?_, rfl⟩
    · simpa using address
    · simpa using count
  | succ n ih =>
    have init := range 0 (Nat.zero_lt_succ n)
    simp only [Nat.mul_zero, BitVec.add_zero] at init
    have stepEnough : width wide ≤ remaining.toNat := by rw [Nat.mul_succ] at enough; omega
    obtain ⟨a, step, frameA, pcA, memA, dstA, remainingA, limitA⟩ :=
      frame.pass wide boundary code pc address count limit stepEnough init.1 init.2
    have widthValue : (BitVec.ofNat 64 (width wide)).toNat = width wide := by cases wide <;> rfl
    have remainingNat :
        (remaining - BitVec.ofNat 64 (width wide)).toNat = remaining.toNat - width wide := by
      rw [Libp2p.Copy.subtraction_nat _ _ (widthValue.symm ▸ stepEnough), widthValue]
    have room : width wide * n ≤ (remaining - BitVec.ofNat 64 (width wide)).toNat := by
      rw [remainingNat]
      rw [Nat.mul_succ] at enough
      omega
    have later : Writable wide output (dst + BitVec.ofNat 64 (width wide)) n := by
      intro k hk
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (width wide), ← Nat.mul_succ]
      exact range (k + 1) (by omega)
    obtain ⟨b, tail, frameB, pcB, memB, dstB, remainingB, limitB⟩ :=
      ih frameA pcA dstA remainingA (fun w => limitA.trans (limit w)) room later
    refine ⟨b, step.append tail, frameB, pcB, ?_, ?_, ?_, limitB.trans limitA⟩
    · exact memB.trans (storeMany_mem p wide n _ memA)
    · simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm (width wide)] using dstB
    · simpa only [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm (width wide)] using remainingB

end Libp2p.Zero.RISCV64
