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


def Initialized (s : Machine) : Prop :=
  ∀ k < 13, ∃ v, (savedReg k).get s = some v

def spillTrace (base sp : Address) : Nat → List Event
  | 0 => []
  | n+1 => spillTrace base sp n ++ [writing base (saveIndex n) (slot sp n)]

theorem spill (stack : Stack l initial sp) (allocated : At l initial (saveIndex 0) s)
    (pointer : G.x2.get s = some sp) (present : Initialized initial)
    (kept : ∀ k < 13, (savedReg k).get s = (savedReg k).get initial)
    (n : Nat) (bound : n ≤ 13) :
    ∃ t, Segment l s t n (spillTrace l.base sp n) ∧ At l initial (saveIndex n) t ∧ Saved l initial sp t n ∧
      ∀ r : G, r.get t = r.get s := by
  induction n with
  | zero => exact ⟨s,.refl _ _,allocated,by simp [Saved],fun _ => rfl⟩
  | succ n ih =>
    have hn : n < 13 := bound
    obtain ⟨t,path,current,saved,same⟩ := ih (by omega)
    obtain ⟨value,hv⟩ := present n hn
    have src := (same _).trans ((kept n hn).trans hv)
    obtain ⟨shape,_,sum,next,_⟩ := spillSites l.base sp hn
    have write := stack.write n (by omega)
    obtain ⟨one,after⟩ := current.sd (savedReg n).idx (disp n) ((same _).trans pointer)
      (fun _ eq => (savedReg n).prepared (((savedReg n).same eq).trans src) _ _)
      shape sum write next
    refine ⟨_,path.append one,after,?_,fun r => (storeStep_get r _ _).trans (same r)⟩
    intro k hk
    by_cases eq : k = n
    · subst k
      exact hv.trans (congrArg some (write.readback value _ t).symm)
    · rw [stack.other (by omega) (by omega) (Ne.symm eq)]
      exact saved k (by omega)

theorem allocate {top : Address} (entry : At l initial 0 initial)
    (pointer : G.x2.get initial = some top) (present : Initialized initial)
    (stack : Stack l initial (top - 176)) :
    ∃ t, Segment l initial t 14 (plain l.base 0 :: spillTrace l.base (top - 176) 13) ∧ At l initial 14 t ∧
      Saved l initial (top - 176) t 13 ∧ G.x2.get t = some (top - 176) ∧
      ∀ r : G, r ≠ .x2 → r.get t = r.get initial := by
  obtain ⟨one,allocated⟩ := entry.addi .x2 .x2 (-176) pointer rfl (sequential_eq _ 0 1 rfl)
  let a := regStep l.base 0 .x2 (top + (-176 : BitVec 12).signExtend 64) initial
  have spNow : G.x2.get a = some (top - 176) := by
    unfold a
    rw [regStep_get,if_pos rfl,BitVec.sub_eq_add_neg]
    rfl
  have keep (r : G) (neq : r ≠ .x2) : r.get a = r.get initial := by
    unfold a
    rw [regStep_get,if_neg neq]
  obtain ⟨t,rest,at14,saved,same⟩ := spill stack allocated spNow present
    (fun k hk => keep _ (savedReg_ne_sp hk)) 13 (Nat.le_refl _)
  exact ⟨t,one.append rest,at14,saved,(same _).trans spNow,fun r h => (same r).trans (keep r h)⟩

#print axioms allocate

end Libp2p.PeerFind.RISCV64
