import Proofs.MuxEndFrameARM64Equal
namespace Libp2p.MuxEndFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem frameResultStable (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (result b s q) := by
  let u := roll b s (path q)
  obtain ⟨_,_,pc,live,p,a,d,sp,fp,lr,mem,_,_⟩ := check e
  by_cases hit : matched q
  case neg =>
    rw [if_neg hit] at pc lr
    by_cases h : finish q
    case pos =>
      rw [if_pos h] at pc p a d lr
      have call := e.finEntry h u pc live p a d sp fp lr mem
      obtain ⟨v,_,_,_,out,_⟩ := StreamRemoteFin.ARM64.verified call
      obtain ⟨st,_,_⟩ := guardFin e h p a mem out
      have same : v.mem = result b s q := by
        rw [out,result,if_neg hit,if_pos h]
        change StreamRemoteFin.ARM64.ptr u = slot (ptr s) q at p
        change StreamRemoteFin.ARM64.arg u = actions s at a
        change u.mem = pending s q at mem
        unfold StreamRemoteFin.ARM64.result
        rw [p,a,mem]
      rw [← same]
      exact st
    rw [result,if_neg hit,if_neg h]
    exact changes e
  rw [if_pos hit] at pc lr
  have nf : ¬finish q := fun h => hit.2 h.2.1
  rw [if_neg nf] at p a d
  have call := e.childEntry hit u pc live p a d sp fp lr mem
  obtain ⟨v,_,_,_,out,foot⟩ := StreamKill.ARM64.verified call
  obtain ⟨st,_,_⟩ := guardFrame e hit call d sp p mem out foot
  have same : v.mem = result b s q := by
    rw [out]
    change ptr u = ptr s at p
    change u.mem = pending s q at mem
    change u.sp = frame s at sp
    change u.readReg64 .x29 = frame s at fp
    change u.readReg64 .lr = b+76 at lr
    change StreamKill.ARM64.ptr u = ptr s at p
    change StreamKill.ARM64.arg u = arg s at a
    change StreamKill.ARM64.actions u = actions s at d
    rw [result,if_pos hit]
    unfold StreamKill.ARM64.result StreamKill.ARM64.nested StreamKill.ARM64.pending
      StreamKill.ARM64.pair StreamKill.ARM64.frame StreamFree.ARM64.result StreamFree.ARM64.spills
      StreamFree.ARM64.marshal StreamFree.ARM64.saved StreamFree.ARM64.pair StreamFree.ARM64.frame
    simp [StreamFree.ARM64.ptr, StreamFree.ARM64.arg,StreamKill.ARM64.ptr,StreamKill.ARM64.arg,
      StreamKill.ARM64.actions,ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.x29,Reg.lr,nested] at p a d fp lr ⊢
    simp [mem,sp,fp,lr,p,a,d]

  rw [← same]
  exact st

end Libp2p.MuxEndFrame.ARM64
