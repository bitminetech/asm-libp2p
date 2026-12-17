import Requirements.ShellDropARM64LinuxEqual
import Proofs.ShellDropARM64LinuxNative
namespace Libp2p.ShellDrop.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {l : Lease} {q : Request}
open ShellConnEvent

theorem assemble (post : Post) (claim : ∀ b s q t n, Preserved s t → Out s q t →
    Footprint s q t → n ≤ 28 → post b s q t n) : Results post := by
  intro b s l q e
  have frameOK (t : State) (mem : FinalMemory s q t.mem) : Footprint s q t := by
    unfold FinalMemory at mem
    intro p hp
    rw [mem]
    exact (resultOK e).2.2.2 p hp
  obtain ⟨x,enter,h⟩ := check e
  refine ⟨x,enter,?_⟩
  by_cases ok : Fits q
  · rw [if_pos ok]
    obtain ⟨u,step,call⟩ := take e ok h
    refine ⟨by simp [released,ok],by simp [remaining,ok],u,step,ready e call,?_⟩
    intro v reply
    obtain ⟨ip,live,held,stk,mem,lr⟩ := completed call reply
    obtain ⟨t,finish,abi,rc,eq⟩ := done e ip live held stk mem lr
    have finalMem : FinalMemory s q t.mem := eq.symm ▸ mem
    refine ⟨t,finish,claim _ _ _ _ _ abi ⟨by simpa [status,ok] using rc,finalMem⟩
      (frameOK _ finalMem) ?_⟩
    exact Nat.le_refl 28
  · rw [if_neg ok]
    obtain ⟨ip,live,held,stk,mem,_,_,_,_,_,_,lr⟩ := h
    rw [if_neg ok] at ip
    have unchanged : FinalMemory s q x.mem := by
      simp [FinalMemory,result,commit,ok,mem]
    obtain ⟨t,finish,abi,rc,eq⟩ := deny e ip live held stk unchanged lr
    have finalMem : FinalMemory s q t.mem := eq.symm ▸ unchanged
    refine ⟨by simp [released,ok],by simp [remaining,ok],t,finish,
      claim _ _ _ _ _ abi ⟨by simpa [status,ok] using rc,finalMem⟩ (frameOK _ finalMem) ?_⟩
    exact (show 10 ≤ 28 by decide)

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ _ h _ _ => h)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ h _ _ _ => h)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ _ _ h _ => h)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ _ _ _ h => h)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ a b c _ => ⟨a,b,c⟩)
  have pub : PublicTraceClaim := by
    apply assemble
    intro b s q t n _ _ _ _ y p sp ctx ev err layout
    obtain ⟨size,offset,count⟩ := layout
    simp [checkTrace,takeTrace,doneTrace,denyTrace,frame,sp,ctx,ev,err,
      dest,Fits,Request.length,Request.room,Request.cursor,size,offset,count]
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellDrop.ARM64.Linux
