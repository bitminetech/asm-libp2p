import Proofs.ShellAcceptPendingRISCV64Search
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem launch (b : Boundary p s base state stop) :
    ∃ v, Prefix p base stop state s (launchTrace base state) v ∧
      Located p s base state v (reserve state.request) ∧
      v.mem = (savedFrame p state stop s).mem := by
  obtain ⟨t,start,l,sp,ctx,ev,fd,_,same,mem⟩ := setup b
  have first := same.listWord b 0 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at first
  obtain ⟨u,room,ul,us,uc,ue,uf,left,off,cnt,threshold,um⟩ :=
    doRoom b l sp ctx ev fd (first.trans b.extentRead)
      ((same.listWord b 8 (by decide)).trans b.offsetRead)
      ((same.listWord b 16 (by decide)).trans b.countRead)
  have step := branch17 b ul left threshold
  rw [roomWord _ b.valid,show (56#64).toNat = 56 from rfl] at step
  unfold launchTrace reserve
  by_cases small : state.request.room < 56
  · rw [if_pos small,if_pos small,List.append_nil]
    rw [if_pos small] at step
    exact ⟨_,start.append (room.append step),⟨ul.jumped,
      (reg_jumped _ _ _ _ _ (by decide) (by decide)).trans us⟩,um.trans mem⟩
  rw [if_neg small,if_neg small]
  rw [if_neg small] at step
  have live : Live p s base (fallthrough base 17 u) 18 := ul.fallen rfl
  obtain ⟨w,init,wl,ws,wc,we,wf,ptr,dst,n,wm⟩ :=
    doInit b live (q:=state.request)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans us)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans uc)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans ue)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans uf)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans off)
      ((reg_fallen _ _ _ _ (by decide) (by decide)).trans cnt)

  have pos : Chosen state 0 w :=
    ⟨⟨ws,wc,we,wf⟩,by simpa [Args.slot,word] using ptr,
      by simpa [Request.cursor,word,BitVec.ofNat_add,BitVec.add_assoc] using dst⟩
  have eq : w.mem = t.mem := wm.trans um
  obtain ⟨v,run,location,vm⟩ := findSlot b 0 16 (by decide) wl pos n (same.congr eq)
  exact ⟨v,start.append ((room.append step).append (init.append run)),location,vm.trans (eq.trans mem)⟩

end Libp2p.ShellAcceptPending.RISCV64
