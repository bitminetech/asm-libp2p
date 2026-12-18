import Proofs.ShellAcceptPendingRISCV64Commit
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem decideReply (b : Boundary p s base state stop) (links : Linked p s base state)
    {j : Nat} (sel : reserve state.request = some j)
    {d : Reply} (r : Resume p base state d u t)
    (l : Live p s base t 38) (h : Held p s state stop state.request t) (c : Chosen state j t) :
    Decision p s base state stop j d t := by
  unfold Decision
  split
  · rename_i err
    have br := branch38 b l r.result
    rw [if_pos ((sign d).mpr err)] at br
    exact finishStep b l.jumped ((reg_jumped _ _ _ _ _ (by decide) (by decide)).trans c.sp)
      (h.saved.congr rfl) br (by simp [published,reference,sel,err];rfl) (h.memory.congr rfl)
  · rename_i ok
    obtain ⟨space,_,_⟩ := available sel
    obtain ⟨a,path,ready,am,go⟩ := optionCall b links l c h r.result ok
    refine ⟨a,path,ready,am,?_⟩
    intro v reply
    obtain ⟨vl,vh,vc,key⟩ := go v reply
    obtain ⟨sourceEq,fit⟩ := r.peer ok
    have val := ((optionRetains b t).congr (reply.memory.trans am)).valueEq.trans sourceEq
    obtain ⟨m,w,run,mm,converted,wl,wh,wc,fd⟩ := convert b links space vh vl vc key val fit
    exact ⟨m,w,run,mm,converted,commit b wh sel ok wl wc fd⟩

theorem run (b : Boundary p s base state stop) (links : Linked p s base state) :
    Executed p s base state stop := by
  obtain ⟨t,path,l,mem⟩ := launch b
  have same := (saving b).2.congr mem
  have front := Same.listWord b same 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at front
  have h : Held p s state stop state.request t :=
    ⟨b.valid,rfl,rfl,(saving b).1.congr mem,front.trans b.extentRead,
      (Same.listWord b same 8 (by decide)).trans b.offsetRead,
      (Same.listWord b same 16 (by decide)).trans b.countRead,
      fun x free => same x (fun hit => free (.inl hit))⟩
  unfold Executed
  dsimp only
  cases sel : reserve state.request with
  | none =>
    rw [sel,Located] at l
    exact finishStep b l.1 l.2 h.saved path mem h.memory
  | some j =>
    rw [sel,Located] at l
    obtain ⟨u,openPath,ready,um,next⟩ := prepare b links l.1 l.2 h path
    refine ⟨u,openPath,ready,um.trans (by apply VarintLength.RISCV64.patchWord_mem_congr;exact mem),?_⟩
    intro d v reply
    obtain ⟨vl,vh,vc⟩ := next d v reply
    exact decideReply b links sel reply vl vh vc

end Libp2p.ShellAcceptPending.RISCV64
