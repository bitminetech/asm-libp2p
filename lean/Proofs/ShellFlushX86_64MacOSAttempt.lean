import Models.ShellFlushX86_64MacOSDispatch
import Proofs.ShellFlushX86_64MacOSCheck
import Proofs.ShellFlushX86_64MacOSNative
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


variable {y : Cpu} {tr : List Observation} {n0 : Nat} {rc : Reply}

theorem singleNil : Single r b v [] v :=
  ⟨.stop _,fun _ h => segment_unique h (.stop _) rfl⟩

theorem attempt (e : Boundary r τ b s q l) (post : Continue)
    (more : n0 < used s) (valid : ValidReply 35 (used s-n0) rc)
    (path : Single r b y tr t) (active : StateAt b s 65 t.mem t)
    (c : cursor s (word n0) (word (used s)) 0 t)
    (localMem : Stable (temporary τ s) s.mem t.mem) (save : saved s t.mem)
    (continueAt : ∀ z pre v, Single r b z pre v → StateAt b s 105 v.mem v →
      cursor s (word n0) (word (used s)) 0 v → v.regs.rax = response rc →
      Stable (temporary τ s) s.mem v.mem → saved s v.mem → post z (pre ++ answered b s rc)) :
    ∃ u, Single r b y (tr ++ sendTrace b s) u ∧
      SendReady r b s l ⟨n0,used s-n0,rc⟩ u ∧
      ∀ v, SendReply τ rc u v → resumeRun r τ b s rc post v := by
  obtain ⟨u,run,atU,mem,fd,addr,len,flags⟩ := sendStep e localMem active c
  have scratch : Stable (Workspace τ s) t.mem u.mem := by
    rw [mem]
    exact outgoingStable s _ _
  have us := thenWrite localMem (tempOnly scratch)
  have su := save.keep scratch (fun _ hit => hit.2)
  have native := nativeReady e (localOnly us) atU e.apiCode
  have diff : word (used s) - word n0 = word (used s-n0) := by
    have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel (Nat.le_of_lt more))
    rw [BitVec.ofNat_add] at eq
    unfold word
    rw [← eq,BitVec.add_sub_cancel]
  rw [diff] at len
  have data := e.data n0 (used s-n0) (by omega)
  refine ⟨u,singleAppend path run,⟨native,e.lease,fd,addr,len,flags,data,?_⟩,?_⟩
  · exact fun j hj => dataStable e us n0 j (by dsimp only at hj; omega)
  rintro v ⟨reply,value⟩
  obtain ⟨atV,cv,written⟩ := resumeAt (off:=89) e atU reply
  have vs := thenWrite us (tempOnly written)
  have sv := su.keep written (fun _ hit => hit.2)
  obtain ⟨x,check,lx,cx,raw⟩ := checkStep e (localOnly vs) atV cv value
  have xmem := lx.2.2.2.2
  have xs : Stable (temporary τ s) s.mem x.mem := by rw [xmem];exact vs
  have sx : saved s x.mem := by rw [xmem];exact sv
  unfold resumeRun
  rw [show (-1 : Word) = 18446744073709551615#64 from rfl]
  by_cases failed : rawResult rc = 18446744073709551615#64
  · rw [if_pos failed]
    rw [if_pos failed] at lx
    obtain ⟨z,err,atZ,mz⟩ := errnoStep e vs lx cx
    have errTemp : Stable (Workspace τ s) v.mem z.mem := by
      rw [mz]
      exact outgoingStable s _ _
    have zs := thenWrite vs (tempOnly errTemp)
    have sz := sv.keep errTemp (fun _ hit => hit.2)
    refine ⟨z,singleAppend check err,nativeReady e (localOnly zs) atZ e.errorCode,?_⟩
    rintro w ⟨back,ptr,number⟩
    obtain ⟨atW,cw,errWrites⟩ := resumeAt (off:=100) e atZ back
    have ws := thenWrite zs (tempOnly errWrites)
    have sw := sz.keep errWrites (fun _ hit => hit.2)
    have lo := e.limit
    have invalid (n : Nat) (size : n ≤ used s-n0) : word n ≠ 18446744073709551615#64 := by
      intro eq
      have x := congrArg BitVec.toNat eq
      simp [word] at x
      omega
    have pos : -(word (errorCode rc)) = response rc := by
      cases rc with
      | accepted n => exact (invalid n valid failed).elim
      | blocked => rfl
      | failed _ => rfl
    have small : (word (errorCode rc)).toNat < 2^32 := by
      cases rc with
      | accepted n => exact (invalid n valid failed).elim
      | blocked => decide
      | failed n =>
        change 0 < n ∧ n < 2^32 ∧ n ≠ 35 at valid
        simp [word,errorCode];omega
    obtain ⟨a,neg,la,ca,res⟩ := negativeStep e (localOnly ws) atW cw ptr number small
    rw [pos] at res
    refine continueAt w _ a neg ?_ ca res ?_ ?_
    · exact ⟨la.1,la.2.1,la.2.2.1,la.2.2.2.1,rfl⟩
    · rw [la.2.2.2.2];exact ws
    · rw [la.2.2.2.2];exact sw
  · rw [if_neg failed]
    rw [if_neg failed] at lx
    have good : rawResult rc = response rc := by
      cases rc <;> first | rfl | exact (failed rfl).elim
    exact continueAt v _ x check ⟨lx.1,lx.2.1,lx.2.2.1,lx.2.2.2.1,rfl⟩ cx (raw.trans good) xs sx

end Libp2p.ShellFlush.X86_64.MacOS
