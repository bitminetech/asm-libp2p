import Proofs.StreamFreeARM64Equal
import Proofs.StreamKillARM64Pending
namespace Libp2p.StreamKill.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 660000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem restore (e : CallBoundary b s q) (pc : t.pc = b+172) (live : t.status = .Running)
    (sp : t.sp = frame s) (other : ambient t = ambient {s with sp := frame s})
    (kept : StreamReset.ARM64.Kept s t)
    (st : Stable (owned s q) s.mem t.mem)
    (fp : t.mem.read64 (frame s) = s.readReg64 .x29)
    (lr : t.mem.read64 (frame s+8) = s.readReg64 .lr) (status : ptr t = 0) :
    ∃ u, Segment b t (exitPath b s) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = t.mem := by
  have g0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have g1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have d := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have im := loaded e st
  have back : frame s + 16#64 = s.sp := BitVec.sub_add_cancel _ _
  let tail : List (Fin 45) := [43,44]
  simp [State.spAligned,sp,State.readReg64,RegFile.read,word] at d lr fp g0 g1
  have loc : Located b t tail := by
    simp [tail,Located,scalar,State.setPC,State.writeReg64,allowed,address,r64,pc,live,sp,
      RegFile.read,RegFile.write,im,g0,g1,State.spAligned,d]
  have recd : trace b t tail = exitPath b s := by
    simp [tail,trace,exitPath,scalar,address,r64,State.setPC,State.writeReg64,RegFile.write,
      instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,pc,sp,State.readReg64]
  refine ⟨roll b t tail,recd ▸ loc.run,⟨?_,?_,?_⟩,?_,rfl⟩
  · simp [tail,roll,scalar,address,r64,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64,sp,lr]
  · simp [ambient,sp] at other
    simpa [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,ambient,sp,back] using other
  · intro j hj
    by_cases last : j = 31#5
    · subst j; rfl
    by_cases a : j = 29#5
    · subst j
      simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,sp,fp]
    by_cases c : j = 30#5
    · subst j
      simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,sp,lr]
    have prev := kept j hj a c last
    simp [State.readReg64,RegFile.read,last] at prev
    simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,last,a,c,prev]
  · simpa [ptr,HeapFree.ARM64.ptr,tail,roll,scalar,address,r64,State.setPC,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write] using status

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  let u := roll b s (path q)
  obtain ⟨loc,tr,pc,live,p,a,sp,fp,lr,mem,ambientEq,kept⟩ := check e
  have enter : Segment b s (entry b s q) u := tr ▸ loc.run
  have call := e.freeEntry u pc live p a sp fp lr mem
  obtain ⟨v,run,abi,⟨status,out⟩,foot⟩ := StreamFree.ARM64.verified call
  obtain ⟨st,fp0,lr0⟩ := guardFrame e sp p mem out foot
  have other := abi.2.1.trans ambientEq
  have stack : v.sp = frame s := congrArg State.sp other
  have running : v.status = .Running := (congrArg State.status abi.2.1).trans live
  have regs : StreamReset.ARM64.Kept s v :=
    fun j hj h1 h2 h3 => (abi.2.2 j hj).trans (kept j hj h1 h2 h3)
  obtain ⟨t,exit,pr,z,m⟩ := restore e (abi.1.trans lr) running stack other regs st fp0 lr0 status
  refine ⟨t,⟨u,v,enter,call,run,exit⟩,pr,z,m.trans (out.trans ?_),?_⟩
  · change ptr u = ptr s at p
    change u.mem = pending s q at mem
    change u.sp = frame s at sp
    change u.readReg64 .x29 = frame s at fp
    change u.readReg64 .lr = b+172 at lr
    change StreamFree.ARM64.ptr u = StreamFree.ARM64.ptr s at p
    change StreamFree.ARM64.arg u = StreamFree.ARM64.arg s at a
    unfold result StreamFree.ARM64.result StreamFree.ARM64.spills StreamFree.ARM64.marshal
      StreamFree.ARM64.saved StreamFree.ARM64.pair StreamFree.ARM64.frame
    rw [p,a,mem,sp,fp,lr]
    rfl
  · unfold Footprint; rw [m]; exact ⟨st.1,st.2.2.2⟩

end Libp2p.StreamKill.ARM64
