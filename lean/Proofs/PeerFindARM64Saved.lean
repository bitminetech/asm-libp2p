import Proofs.PeerFindARM64Spill

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

open VarintLength.ARM64 (read64_after_write64)

theorem saved_changes (s : State) (sp : Address) :
    FrameChanges sp s.mem (savedMemory s sp) := by
  have inside (i : Nat) (hi : i + 8 ≤ 160) (a : Address)
      (ha : Span (sp + BitVec.ofNat 64 i) 8 a) : Span (below sp) 176 a := by
    have u : Span sp 160 a := subspan hi ha
    exact subspan (offset := 16) (size := 160) (by decide) (by rw [pop_below]; exact u)
  unfold savedMemory
  refine FrameChanges.write_at ?_ _ (inside 88 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 80 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 72 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 64 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 56 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 48 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 40 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 32 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 24 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 16 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 8 (by decide))
  refine FrameChanges.write_at ?_ _ (inside 0 (by decide))
  exact FrameChanges.refl _ _

def Saved (s : State) (sp : Address) (m : Memory) : Prop :=
  m.read64 (sp + 0#64) = s.readReg64 (.gpr 29) ∧
  m.read64 (sp + 8#64) = s.readReg64 (.gpr 30) ∧
  m.read64 (sp + 16#64) = s.readReg64 (.gpr 19) ∧
  m.read64 (sp + 24#64) = s.readReg64 (.gpr 20) ∧
  m.read64 (sp + 32#64) = s.readReg64 (.gpr 21) ∧
  m.read64 (sp + 40#64) = s.readReg64 (.gpr 22) ∧
  m.read64 (sp + 48#64) = s.readReg64 (.gpr 23) ∧
  m.read64 (sp + 56#64) = s.readReg64 (.gpr 24) ∧
  m.read64 (sp + 64#64) = s.readReg64 (.gpr 25) ∧
  m.read64 (sp + 72#64) = s.readReg64 (.gpr 26) ∧
  m.read64 (sp + 80#64) = s.readReg64 (.gpr 27) ∧
  m.read64 (sp + 88#64) = s.readReg64 (.gpr 28)

theorem Saved.transfer {s : State} {sp : Address} {m n : Memory}
    (h : Saved s sp m) (a : Agree n m sp 96) : Saved s sp n := by
  have word (i : Nat) (hi : i+8 ≤ 96) :
      n.read64 (sp + BitVec.ofNat 64 i) = m.read64 (sp + BitVec.ofNat 64 i) :=
    (a.subspan hi).read64
  unfold Saved
  rw [word 0 (by decide),
    word 8 (by decide),
    word 16 (by decide),
    word 24 (by decide),
    word 32 (by decide),
    word 40 (by decide),
    word 48 (by decide),
    word 56 (by decide),
    word 64 (by decide),
    word 72 (by decide),
    word 80 (by decide),
    word 88 (by decide)]
  exact h

set_option maxHeartbeats 5000000 in
theorem saved (s : State) (sp : Address) : Saved s sp (savedMemory s sp) := by
  unfold Saved savedMemory
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [read_other_argument _ _ _ 0 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 64 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 56 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 48 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 40 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 32 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 24 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 16 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 0 8 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 8 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 64 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 56 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 48 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 40 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 32 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 24 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 8 16 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 16 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 64 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 56 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 48 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 40 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 32 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 16 24 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 24 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 24 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 24 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 24 64 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 24 56 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 24 48 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 24 40 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 24 32 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 32 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 32 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 32 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 32 64 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 32 56 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 32 48 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 32 40 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 40 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 40 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 40 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 40 64 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 40 56 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 40 48 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 48 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 48 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 48 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 48 64 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 48 56 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 56 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 56 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 56 72 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 56 64 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 64 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 64 80 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 64 72 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 72 88 (by decide) (by decide) (by decide),
        read_other_argument _ _ _ 72 80 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read_other_argument _ _ _ 80 88 (by decide) (by decide) (by decide),
        read64_after_write64]
  · rw [read64_after_write64]

#print axioms saved
end Libp2p.PeerFind.ARM64
