import Proofs.StreamKillARM64Equal
import Proofs.MuxEndFrameARM64Pending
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

theorem restore (e : CallBoundary b s q) (pc : t.pc = b+76) (live : t.status = .Running)
    (sp : t.sp = frame s) (other : ambient t = ambient {s with sp := frame s})
    (kept : StreamReset.ARM64.Kept s t)
    (st : Stable (owned s q) s.mem t.mem)
    (fp : t.mem.read64 (frame s) = s.readReg64 .x29)
    (lr : t.mem.read64 (frame s+8) = s.readReg64 .lr) :
    ∃ u, Segment b t (exitPath b s) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = t.mem := by
  have g0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have g1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have d := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have im := loaded e st
  have back : frame s + 16#64 = s.sp := BitVec.sub_add_cancel _ _
  let tail : List (Fin 22) := [19,20,21]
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
    simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,last,a,c,prev,show j ≠ 0#5 by intro z; subst j; contradiction]
  · simp [ptr,HeapFree.ARM64.ptr,tail,roll,scalar,address,r64,State.setPC,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write]

theorem afterFin (e : CallBoundary b s q) (hf : finish q) (pc : t.pc = b+68) (live : t.status = .Running)
    (sp : t.sp = frame s) (other : ambient t = ambient {s with sp := frame s})
    (kept : StreamReset.ARM64.Kept s t)
    (st : Stable (owned s q) s.mem t.mem)
    (fp : t.mem.read64 (frame s) = s.readReg64 .x29)
    (lr : t.mem.read64 (frame s+8) = s.readReg64 .lr) :
    ∃ u, Segment b t (resume b q ++ exitPath b s) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = t.mem := by
  have g0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have g1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have d := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have im := loaded e st
  have back : frame s + 16#64 = s.sp := BitVec.sub_add_cancel _ _
  let tail : List (Fin 22) := [17,19,20,21]
  simp [State.spAligned,sp,State.readReg64,RegFile.read,word] at d lr fp g0 g1
  have loc : Located b t tail := by
    simp [tail,Located,scalar,State.setPC,State.writeReg64,allowed,address,r64,pc,live,sp,
      RegFile.read,RegFile.write,im,g0,g1,State.spAligned,d]
  have recd : trace b t tail = resume b q ++ exitPath b s := by
    simp [tail,trace,resume,hf,exitPath,scalar,address,r64,State.setPC,State.writeReg64,RegFile.write,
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
    simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,last,a,c,prev,show j ≠ 0#5 by intro z; subst j; contradiction]
  · simp [ptr,HeapFree.ARM64.ptr,tail,roll,scalar,address,r64,State.setPC,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write]

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  let u := roll b s (path q)
  obtain ⟨loc,tr,pc,live,p,a,d,sp,fp,lr,mem,ambientEq,kept⟩ := check e
  have enter : Segment b s (entry b s q) u := tr ▸ loc.run
  by_cases hit : matched q
  case neg =>
    rw [if_neg hit] at pc lr
    by_cases h : finish q
    case pos =>
      rw [if_pos h] at pc p a d lr
      have call := e.finEntry h u pc live p a d sp fp lr mem
      obtain ⟨v,run,abi,_,out,_⟩ := StreamRemoteFin.ARM64.verified call
      obtain ⟨st,fp0,lr0⟩ := guardFin e h p a mem out
      have other := abi.2.1.trans ambientEq
      have stack : v.sp = frame s := congrArg State.sp other
      have running : v.status = .Running := (congrArg State.status abi.2.1).trans live
      have regs : StreamReset.ARM64.Kept s v :=
        fun j hj h1 h2 h3 => (abi.2.2 j hj).trans (kept j hj h1 h2 h3)
      obtain ⟨t,exit,pr,z,m⟩ := afterFin e h (abi.1.trans lr) running stack other regs st fp0 lr0
      refine ⟨t,⟨u,v,enter,by rw [if_neg hit,if_pos h]; exact ⟨call,run⟩,exit⟩,pr,z,m.trans (out.trans ?_),?_⟩
      · rw [result,if_neg hit,if_pos h]
        change StreamRemoteFin.ARM64.ptr u = slot (ptr s) q at p
        change StreamRemoteFin.ARM64.arg u = actions s at a
        change u.mem = pending s q at mem
        unfold StreamRemoteFin.ARM64.result
        rw [p,a,mem]
      · unfold Footprint; rw [m]; exact ⟨st.1,st.2.2.2⟩
    rw [if_neg h] at pc
    have st : Stable (owned s q) s.mem u.mem := by rw [show u.mem = pending s q from mem]; exact changes e
    have saved (k : Nat) (bound : k+8 ≤ 16) :
        u.mem.read64 (frame s+word k) = (pair s).read64 (frame s+word k) := by
      rw [show u.mem = pending s q from mem]
      exact (stateWrites e).read64 (fun j hj => (e.stackApart _ (.inl
        (frameWord s k bound ⟨⟨j,hj⟩,rfl⟩))).1)
    have savedFp := saved 0 (by decide)
    simp [word] at savedFp
    have early := StreamReset.ARM64.earlier (s.mem.write64 (frame s) (s.readReg64 .x29))
      (frame s) (s.readReg64 .lr) 0 8 (by decide) (by decide)
    simp [StreamReset.ARM64.address] at early
    obtain ⟨t,ex,pr,z,m⟩ := restore e pc live sp ambientEq kept st
      (savedFp.trans (early.trans (readWordWrite _ _ _))) ((saved 8 (by decide)).trans (readWordWrite _ _ _))
    refine ⟨t,⟨u,u,enter,by rw [if_neg hit,if_neg h],by simpa [resume,h] using ex⟩,pr,z,m.trans ?_,?_⟩
    · rw [result,if_neg hit,if_neg h]; exact mem
    · unfold Footprint; rw [m]; exact ⟨st.1,st.2.2.2⟩
  rw [if_pos hit] at pc lr
  have nf : ¬finish q := fun h => hit.2 h.2.1
  rw [if_neg nf] at p a d
  have call := e.childEntry hit u pc live p a d sp fp lr mem
  obtain ⟨v,run,abi,_,out,foot⟩ := StreamKill.ARM64.verified call
  obtain ⟨st,fp0,lr0⟩ := guardFrame e hit call d sp p mem out foot
  have other := abi.2.1.trans ambientEq
  have stack : v.sp = frame s := congrArg State.sp other
  have running : v.status = .Running := (congrArg State.status abi.2.1).trans live
  have regs : StreamReset.ARM64.Kept s v :=
    fun j hj h1 h2 h3 => (abi.2.2 j hj).trans (kept j hj h1 h2 h3)
  obtain ⟨t,exit,pr,z,m⟩ := restore e (abi.1.trans lr) running stack other regs st fp0 lr0
  refine ⟨t,⟨u,v,enter,by rw [if_pos hit]; exact ⟨call,run⟩,by simpa [resume,nf] using exit⟩,pr,z,m.trans (out.trans ?_),?_⟩
  · change ptr u = ptr s at p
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
  · unfold Footprint; rw [m]; exact ⟨st.1,st.2.2.2⟩

end Libp2p.MuxEndFrame.ARM64
