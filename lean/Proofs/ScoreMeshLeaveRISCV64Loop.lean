import Proofs.ScoreMeshLeaveRISCV64Safe

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def sumTrace (c : Call) (path : List Nat) := visits c path ++ [event c.base 137]

theorem bits (f : BehaviourPenalty.Exceptions) : (Sum.flagWord f).setWidth 5 = addFlags f := by
  unfold Sum.flagWord addFlags
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem loop (c : Call) (x y : Word) :
    ∃ xs, Bounded c 396 xs ∧ ∀ {p s t m f}, Boundary c p s → At c p s t 40 m f →
      t.regs.get? .x13 = some x → t.regs.get? .x14 = some y →
      ∃ u, Segment c.base c.caller t xs u ∧
        At c p s u 138 m (raised f (addFlags (Binary64.rvAdd x y).2)) ∧
        u.regs.get? .x13 = some (Binary64.rvAdd x y).1 ∧
        u.regs.get? .x10 = t.regs.get? .x10 ∧ u.regs.get? .x31 = t.regs.get? .x31 := by
  obtain ⟨path,lim,run⟩ := executeSum x y
  have csr : Bounded c 1 [event c.base 137] := ⟨Nat.le_refl _,safeEvent (emptySafe c) _⟩
  refine ⟨_,(visitsBound c lim).append csr,?_⟩
  intro p s t m f e h r13 r14
  obtain ⟨v,seg,live,preserved,value,flags⟩ := run e h.live r13 r14
  obtain ⟨u,trace,after,mem,ctl,reg⟩ := accrue (j:=138) e live _ flags rfl rfl
  have known : controls v = f := by
    rw [← h.ctl,controls,controls,preserved.reg .fcsr (by simp),preserved.reg .mstatus (by simp)]
  rw [known,bits] at ctl
  refine ⟨u,seg.append (trace (.done _)),⟨after,?_,mem.trans (preserved.mem.trans h.mem),ctl⟩,?_,?_,?_⟩
  · rw [reg _ (by decide) (by decide) (by decide) (by decide),preserved.reg _ (by simp),h.sp]
  · rw [reg _ (by decide) (by decide) (by decide) (by decide),value]
  · rw [reg _ (by decide) (by decide) (by decide) (by decide),preserved.reg _ (by simp)]
  · rw [reg _ (by decide) (by decide) (by decide) (by decide),preserved.reg _ (by simp)]

end Libp2p.ScoreMeshLeave.RISCV64
