import Proofs.OnOpenStreamARM64PathReport
import Proofs.OnOpenStreamARM64Finish
import Proofs.OnOpenStreamARM64Notify
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

def Done (b : Word) (s t : State) (q : Request) :=
  Preserved s t ∧ ptr t = 0 ∧ Matches b s t q ∧ Footprint s t q

theorem failCall (e : CallBoundary b s q) (d : Live s t (b+272)) (mem : t.mem = m)
    (st : Stable (Rest s q) (spilled s) m) (bad : failed q) (pending : Pending b s q m)
    (why : Word) (reason : Memory.read64 m (frame s+40) = why) :
    ∃ z, Chain b s q t z (failureRoute q) ∧ Preserved s z ∧ ptr z = 0 ∧
      z.mem = report b s q m why ∧ Footprint s z q := by
  obtain ⟨u,w,v,pre,call,check,atBranch,after,offset⟩ := notifyCall e d mem st bad pending
  have fixed := reservedSafe e st
  unfold failureRoute
  by_cases fit : ShellEvent.Fits (action q)
  · rw [if_pos fit] at atBranch ⊢
    obtain ⟨base,used⟩ := fieldsAfter e.valid fit (notice s m) s
    rw [← publishEq (b:=b) fit] at base used
    have val := (reasonAfter (m:=m) e fit).trans reason
    obtain ⟨y,rep,d1,data⟩ := stepReport e atBranch after fixed fit why (base.trans offset) used val
    have tag := actionStore e.valid fit fixed 16 (by decide) q.tag
    have last := actionStore e.valid fit tag 24 (by decide) why
    obtain ⟨z,f,abi,status,final,foot⟩ := finish e d1 data last
    refine ⟨z,⟨u,pre,w,call,v,check,y,rep,z,f,rfl⟩,abi,status,?_,foot⟩
    simp only [report,failure,if_pos fit]
    exact final
  · rw [if_neg fit] at atBranch ⊢
    obtain ⟨z,f,abi,status,final,foot⟩ := finish e atBranch after fixed
    refine ⟨z,⟨u,pre,w,call,v,check,z,f,rfl⟩,abi,status,?_,foot⟩
    simp only [report,failure,if_neg fit]
    exact final

end Libp2p.OnOpenStream.ARM64
