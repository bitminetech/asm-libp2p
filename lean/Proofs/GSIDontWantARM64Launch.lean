import Proofs.GSIDontWantARM64Reload
namespace Libp2p.GSSendIds.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem dispatchRun (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Stable (footprint s q) s.mem t.mem := by
  obtain ⟨v,body,ready,closed⟩ := executeBody e
  obtain ⟨t,exit,abi,status,mem⟩ := finish e ready closed
  refine ⟨t,⟨v,body,exit⟩,abi,status,mem,?_⟩
  rw [mem]
  have st := thenWrite (widen (spilled s) (Q:=footprint s q) (fun _ h => .inl (.inl h)))
    (widen closed (fun x z => z.elim (workInside s q x) (fun a => .inl (.inr (.inr a)))))
  exact st

end Libp2p.GSSendIds.ARM64

namespace Libp2p.GSIDontWant.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem sendCall (e : CallBoundary b s q) (d : Live s t (b+152)) (mem : t.mem = m)
     (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.readReg64 .x2 = word n) (ix : t.readReg64 .x3 = cur) (loc : t.readReg64 .x4 = cell) :
    ∃ u, Part b s cur cell sendPath t u ∧ Held s u ∧ AtCall s u (b-65664) (b+176) (ptr s) (arg s+48) (passed b s cur n cell m) := by
  obtain ⟨u,part,h,memory,state,input,retEq⟩ := sendArgs e d mem st p src num ix loc
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩⟩

theorem childRange (span : x.packet.heap.extent = q.size) (site : AtCall s u (b-65664) (b+176) (ptr s) (arg s+48) (passed b s cur n cell m)) :
    ∀ v, GSSendIds.ARM64.footprint u x.packet v → edits s q v := by
  rintro v ((h|h|h)|h)
  · unfold GSSendIds.ARM64.localBytes GSSendIds.ARM64.frame at h
    rw [site.sp] at h
    exact .inr (.inr (.inl h))
  · change Contains (ptr u) x.packet.heap.extent v at h
    rw [site.state,span] at h
    exact .inl h
  · change Contains (arg u) 196712 v at h
    rw [site.input] at h
    exact .inr (.inl h)
  · unfold GSSendIds.ARM64.innerBytes GSSendIds.ARM64.frame at h
    rw [site.sp] at h
    exact .inr (.inr (.inr h))

theorem submitted (held : Held s u) (site : AtCall s u (b-65664) (b+176) (ptr s) (arg s+48) (passed b s cur n cell m)) (x : Entry) :
    GSSendIds.ARM64.result (b-65664) u x.packet = submit b s cur n cell x m := by
  have p := site.state
  have src := site.input
  have fp := held.1
  have lr := site.ret
  simp [ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,Reg.x29,Reg.lr,RegFile.read] at p src fp lr
  simp [submit,GSSendIds.reference,GSSendIds.ARM64.result,GSSendIds.ARM64.reserve,GSSendIds.ARM64.publish,
    GSSendIds.ARM64.spills,GSSendIds.ARM64.eventPtr,GSSendIds.ARM64.frame,GSSendIds.ARM64.ptr,
    GSSendIds.ARM64.arg,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,Reg.x29,Reg.lr,site.mem,site.sp,p,src,fp,lr]

theorem sendOne (e : CallBoundary b s q) (d : Live s t (b+152)) (mem : t.mem = m)
     (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.readReg64 .x2 = word n) (ix : t.readReg64 .x3 = cur) (loc : t.readReg64 .x4 = cell) (h : RowAt b s q cur cell x n m) (span : x.packet.heap.extent = q.size) (yes : eligible q cur x) :
    ∃ u, Chain b s t u (delivery q cur cell x) ∧ Live s u (b+196) ∧
      Stable (Rest s q) (saved s) u.mem ∧ u.mem = submit b s cur n cell x m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x2 = word n ∧ u.readReg64 .x3 = cur ∧ u.readReg64 .x4 = cell := by
  obtain ⟨u,part,held,site⟩ := sendCall e d mem st p src num ix loc
  have entry := h.invoke yes u site
  obtain ⟨v,run,abi,_,res,foot⟩ := GSSendIds.ARM64.dispatchRun entry
  have fx : Stable (edits s q) (passed b s cur n cell m) v.mem := by
    rw [← site.mem]
    exact widen foot (childRange span site)
  have total := thenWrite (submittedSafe b cur n cell st) (widen fx (fun _ h => .inr h))
  have safe := thenWrite (savedAfter s q cur n cell m) fx
  have live : Live s v (b+176) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.1,
      env.trans held.2.1,fun j hj a b c => (keep j hj).trans (held.2.2 j hj a b c)⟩
  obtain ⟨w,last,hw,wm,regs⟩ := reload e live rfl total safe
  rw [delivery,if_pos yes]
  exact ⟨w,⟨u,part,v,⟨site.state,site.input,site.sp,entry,run⟩,w,last,rfl⟩,hw,wm.symm ▸ total,
    wm.trans (res.trans (submitted held site x)),regs⟩

end Libp2p.GSIDontWant.ARM64
