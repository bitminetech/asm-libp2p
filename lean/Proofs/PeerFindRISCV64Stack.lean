import Proofs.PeerFindRISCV64Read
import Proofs.PeerFindRISCV64Write
import Proofs.PeerFindRISCV64Advance

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine}

def saveIndex (k : Nat) : Index := Fin.ofNat 66 (1 + k)
def restoreIndex (k : Nat) : Index := Fin.ofNat 66 (51 + k)
def disp (k : Nat) := BitVec.ofNat 12 (8*k)

def Saved (l : Layout) (initial : Machine) (sp : Address) (t : Machine) (n : Nat) : Prop :=
  ∀ k < n, (savedReg k).get initial = some (wordAt l t (slot sp k))

theorem wordAt_reg (r : G) (i : Index) (v a : Address) :
    wordAt l (regStep l.base i r v s) a = wordAt l s a := rfl

theorem wordAt_go (i : Index) (target a : Address) :
    wordAt l (go l.base i target s) a = wordAt l s a := rfl

theorem wordAt_fall (i : Index) (a : Address) :
    wordAt l (fall l.base i s) a = wordAt l s a := rfl

theorem Stack.other {sp : Address} (stack : Stack l initial sp) {j k : Nat}
    (hj : j < 21) (hk : k < 21) (different : j ≠ k) (idx : Index) (value : Address) :
    wordAt l (storeStep l.base idx (l.p.physical (slot sp j)) value s) (slot sp k) =
      wordAt l s (slot sp k) := by
  apply ByteComparison.RISCV64.mapped_equal
  intro y hy
  apply VarintPut.RISCV64.patchWord_view_outside l.p (prepare l.base idx s)
    (l.p.physical (slot sp j)) value _
  intro x hx
  rw [← (stack.write j hj).contiguous x hx]
  exact stack.separate j hj k hk different x hx y hy

theorem savedReg_ne_sp {k : Nat} (hk : k < 13) : savedReg k ≠ .x2 := by
  have cases13 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem savedReg_injective {j k : Nat} (hj : j < 13) (hk : k < 13)
    (eq : savedReg j = savedReg k) : j = k := by
  have checked : ∀ a b : Fin 13, savedReg a.val = savedReg b.val → a = b := by decide +kernel
  exact congrArg Fin.val (checked ⟨j,hj⟩ ⟨k,hk⟩ eq)

set_option maxHeartbeats 1500000 in
theorem spillSites (b sp : Address) {k : Nat} (hk : k < 13) :
    (siteAt (saveIndex k)).scalar = .STORE (disp k,(savedReg k).idx,G.x2.idx,8) ∧
    (siteAt (restoreIndex k)).scalar = .LOAD (disp k,G.x2.idx,(savedReg k).idx,false,8) ∧
    sp + (disp k).signExtend 64 = slot sp k ∧
    sequential b (saveIndex k) = sitePC b (saveIndex (k+1)) ∧
    sequential b (restoreIndex k) = sitePC b (restoreIndex (k+1)) := by
  have cases13 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl,rfl,rfl,sequential_eq _ _ _ rfl,sequential_eq _ _ _ rfl⟩

#print axioms spillSites

end Libp2p.PeerFind.RISCV64
