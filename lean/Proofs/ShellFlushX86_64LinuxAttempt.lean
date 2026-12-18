import Models.ShellFlushX86_64LinuxDispatch
import Proofs.ShellFlushX86_64LinuxNative
namespace Libp2p.ShellFlush.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


variable {y : Cpu} {tr : List Observation} {n0 : Nat} {rc : Reply}

theorem singleNil : Single r b v [] v :=
  ⟨.stop _,fun _ h => segment_unique h (.stop _) rfl⟩

theorem attempt (e : Boundary r b s q l) (post : Continue)
    (more : n0 < used s) (_valid : ValidReply 11 (used s-n0) rc)
    (path : Single r b y tr t) (active : StateAt b s 65 t.mem t)
    (c : cursor s (word n0) (word (used s)) 0 t)
    (localMem : Stable (stack s) s.mem t.mem) (save : saved s t.mem)
    (continueAt : ∀ z pre v, Single r b z pre v → StateAt b s 98 v.mem v →
      cursor s (word n0) (word (used s)) 0 v → v.regs.rax = response rc →
      Stable (stack s) s.mem v.mem → saved s v.mem → post z (pre ++ answered b s rc)) :
    ∃ u, Single r b y (tr ++ sendTrace b s) u ∧
      SendReady r b s l ⟨n0,used s-n0,rc⟩ u ∧
      ∀ v, SendReply rc u v → resumeRun r b s rc post v := by
  obtain ⟨u,run,atU,mem,fd,addr,len,flags,a4,a5,num⟩ := sendStep e localMem active c
  have scratch : Stable (Workspace s) t.mem u.mem := by
    rw [mem]
    exact outgoingStable s _ _
  have us := thenWrite localMem (tempOnly scratch)
  have su := save.keep scratch (fun _ hit => hit.2)
  have native := nativeReady e (localOnly us) atU e.apiCode rfl
  have diff : word (used s) - word n0 = word (used s-n0) := by
    have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel (Nat.le_of_lt more))
    rw [BitVec.ofNat_add] at eq
    unfold word
    rw [← eq,BitVec.add_sub_cancel]
  rw [diff] at len
  have data := e.data n0 (used s-n0) (by omega)
  refine ⟨u,singleAppend path run,⟨native,e.lease,fd,addr,len,flags,data,?_,⟨a4,a5⟩,num⟩,?_⟩
  · exact fun j hj => dataStable e us n0 j (by dsimp only at hj; omega)
  rintro v ⟨reply,value⟩
  obtain ⟨atV,cv,written⟩ := resumeAt (off:=98) e atU reply
  have vs := thenWrite us (tempOnly written)
  have sv := su.keep written (fun _ hit => hit.2)
  exact continueAt v [] v singleNil atV cv value vs sv

end Libp2p.ShellFlush.X86_64.Linux
