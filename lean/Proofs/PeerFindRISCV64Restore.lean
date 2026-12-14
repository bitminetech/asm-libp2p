import Proofs.PeerFindRISCV64Stack

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {sp : Address}


def restoreTrace (base sp : Address) : Nat → List Event
  | 0 => []
  | n+1 => restoreTrace base sp n ++ [reading base (restoreIndex n) (slot sp n)]

theorem restore (stack : Stack l initial sp) (start : At l initial (restoreIndex 0) s)
    (pointer : G.x2.get s = some sp) (saved : Saved l initial sp s 13)
    (n : Nat) (bound : n ≤ 13) :
    ∃ t, Segment l s t n (restoreTrace l.base sp n) ∧ At l initial (restoreIndex n) t ∧ l.p.view t = l.p.view s ∧
      G.x2.get t = some sp ∧ G.x10.get t = G.x10.get s ∧
      ∀ k < n, (savedReg k).get t = (savedReg k).get initial := by
  induction n with
  | zero => exact ⟨s,.refl _ _,start,rfl,pointer,rfl,by simp⟩
  | succ n ih =>
    have hn : n < 13 := bound
    obtain ⟨t,path,current,mem,ptr,status,same⟩ := ih (by omega)
    obtain ⟨_,shape,sum,_,next⟩ := spillSites l.base sp hn
    have contents : mappedBytes (l.p.view t) (slot sp n) 8 = wordAt l s (slot sp n) := by
      rw [mem]
      rfl
    obtain ⟨one,after⟩ := current.ld (savedReg n) .x2 (disp n) ptr sum shape
      (stack.read n (by omega)) contents next
    refine ⟨_,path.append one,after,?_,?_,?_,?_⟩
    · exact mem
    · rw [regStep_get,if_neg (Ne.symm (savedReg_ne_sp hn)),ptr]
    · have other : G.x10 ≠ savedReg n :=
        (by have all : ∀ k : Fin 13, G.x10 ≠ savedReg k.val := by decide +kernel
            exact all ⟨n,hn⟩)
      rw [regStep_get,if_neg other,status]
    · intro k hk
      rw [regStep_get]
      by_cases eq : k = n
      · subst k
        rw [if_pos rfl,saved n hn]
      · have ne : savedReg k ≠ savedReg n := fun h => eq (savedReg_injective (by omega) hn h)
        rw [if_neg ne]
        exact same k (by omega)

#print axioms restore

end Libp2p.PeerFind.RISCV64
