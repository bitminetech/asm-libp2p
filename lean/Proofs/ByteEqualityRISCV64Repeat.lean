import Proofs.ByteEqualityRISCV64Loop
import Proofs.ByteEquality
import Proofs.Copy

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word)

def PairReadable (inputs : List Region) (left right : Address) (start n : Nat) : Prop :=
  ∀ k < n, (∃ r ∈ inputs, Span r (left + BitVec.ofNat 64 (start + k)) 1) ∧
    (∃ r ∈ inputs, Span r (right + BitVec.ofNat 64 (start + k)) 1)

def foldDifference (p : Placement) (s : Machine) (left right : Address) :
    Nat → Nat → Word → Word
  | _, 0, diff => diff
  | i, n + 1, diff =>
    foldDifference p s left right (i + 1) n
      (diff ||| ((byteAt p s left i).zeroExtend 64 ^^^ (byteAt p s right i).zeroExtend 64))

theorem foldDifference_view {p : Placement} {s t : Machine} (view : p.view s = p.view t)
    (left right : Address) (start n : Nat) (diff : Word) :
    foldDifference p s left right start n diff = foldDifference p t left right start n diff := by
  induction n generalizing start diff with
  | zero => rfl
  | succ n ih => rw [foldDifference, foldDifference, ih]; simp [byteAt, view]

theorem Frame.repeatPass {p : Placement} {base left right : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {count diff : Word} (start n : Nat)
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 16))
    (leftReg : GPR.source.get t = some (left + BitVec.ofNat 64 start))
    (rightReg : GPR.dest.get t = some (right + BitVec.ofNat 64 start))
    (countReg : GPR.sourceOffset.get t = some count) (diffReg : GPR.mode.get t = some diff)
    (length : count.toNat = n) (range : PairReadable inputs left right start n) :
    ∃ u, LocalLog p base inputs output ((List.replicate n loopSites).flatten)
      (repeatEvents base left right start n) t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some (sitePC base 16) ∧ u.mem = t.mem ∧
      GPR.sourceOffset.get u = some 0 ∧
      GPR.mode.get u = some (foldDifference p t left right start n diff) := by
  induction n generalizing start t count diff with
  | zero =>
    have nil : count = 0 := BitVec.eq_of_toNat_eq (by simpa using length)
    subst count
    exact ⟨t, ⟨.done _, .done _⟩, frame, pc, rfl, countReg, diffReg⟩
  | succ n ih =>
    have positive : count ≠ 0 := by intro eq; subst count; simp at length
    have reads := range 0 (by omega)
    simp only [Nat.add_zero] at reads
    obtain ⟨a, step, frameA, pcA, memA, leftA, rightA, countA, diffA⟩ :=
      frame.loopPass boundary code pc leftReg rightReg countReg diffReg positive reads.1 reads.2
    have nextLength : (count + (-1)).toNat = n := by
      rw [← BitVec.sub_eq_add_neg, Libp2p.Copy.subtraction_nat]
      · simp; omega
      · simp; omega
    have leftNext : GPR.source.get a = some (left + BitVec.ofNat 64 (start + 1)) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact leftA
    have rightNext : GPR.dest.get a = some (right + BitVec.ofNat 64 (start + 1)) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact rightA
    have later : PairReadable inputs left right (start + 1) n := by
      intro k hk
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using range (k + 1) (by omega)
    obtain ⟨u, tail, frameU, pcU, memU, countU, diffU⟩ :=
      ih (start + 1) frameA pcA leftNext rightNext countA diffA nextLength later
    refine ⟨u, step.append tail, frameU, pcU, memU.trans memA, countU, ?_⟩
    have views : p.view a = p.view t := by
      cases a
      cases t
      simp_all [Placement.view]
    rw [foldDifference_view views] at diffU
    exact diffU

end Libp2p.ByteEquality.RISCV64
