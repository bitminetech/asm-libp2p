import Proofs.StreamProposeARM64Queue
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem finishGossip (e : CallBoundary b s q) (side : q.proposals = 0) (h : Resume b s t q) :
    ∃ u, Segment b t (resumeTrace b s) u ∧ Preserved s u ∧ ptr u = status q ∧ u.mem = result b s q ∧ Footprint s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,val,mem,st,fp,lr⟩ := h
  rw [if_pos side] at pc
  have im := loaded e st
  have al := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have rd0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have rd1 := st.2.1 _ _ (e.stack 1 (by decide)).1
  have pop : frame s + 64#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [ptr,HeapFree.ARM64.ptr,Reg.x29,Reg.lr,State.spAligned,State.readReg64,RegFile.read,word] at rd0 rd1 fp lr al val
  let xs : List (Fin 26) := [17,24,25]
  have check : Located b t xs ∧ trace b t xs = resumeTrace b s ∧ Preserved s (roll b t xs) ∧
      ptr (roll b t xs) = status q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,PeerRelease.ARM64.permitted,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Preserved,
      ptr,arg,HeapFree.ARM64.ptr,evalAddrMode,MemWidth.bytes,resumeTrace,
      pc,sp,live,im,al,rd0,rd1,pop,fp,lr,val]
    constructor
    · simpa [ambient,sp,live] using am
    intro i hi
    by_cases a : i = 29#5
    · subst i; simp
    by_cases d : i = 30#5
    · subst i; simp
    simpa [State.readReg64,RegFile.read,a,d] using regs i hi a d
  obtain ⟨loc,tr,abi,value⟩ := check
  exact ⟨_,tr ▸ loc.run,abi,value,mem,st.1,st.2.2.2⟩

theorem finishApp (e : CallBoundary b s q) (side : q.proposals ≠ 0) (h : Resume b s t q) :
    ∃ u, Segment b t (endTrace b s) u ∧ Preserved s u ∧ ptr u = status q ∧ u.mem = result b s q ∧ Footprint s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,val,mem,st,fp,lr⟩ := h
  rw [if_neg side] at pc
  have im := loaded e st
  have al := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have rd0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have rd1 := st.2.1 _ _ (e.stack 1 (by decide)).1
  have pop : frame s + 64#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [ptr,HeapFree.ARM64.ptr,Reg.x29,Reg.lr,State.spAligned,State.readReg64,RegFile.read,word] at rd0 rd1 fp lr al val
  let xs : List (Fin 26) := [24,25]
  have check : Located b t xs ∧ trace b t xs = endTrace b s ∧ Preserved s (roll b t xs) ∧
      ptr (roll b t xs) = status q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,PeerRelease.ARM64.permitted,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Preserved,
      ptr,arg,HeapFree.ARM64.ptr,evalAddrMode,MemWidth.bytes,endTrace,
      pc,sp,live,im,al,rd0,rd1,pop,fp,lr,val]
    constructor
    · simpa [ambient,sp,live] using am
    intro i hi
    by_cases a : i = 29#5
    · subst i; simp
    by_cases d : i = 30#5
    · subst i; simp
    simpa [State.readReg64,RegFile.read,a,d] using regs i hi a d
  obtain ⟨loc,tr,abi,value⟩ := check
  exact ⟨_,tr ▸ loc.run,abi,value,mem,st.1,st.2.2.2⟩

theorem verified (e : CallBoundary b s q) :
    ∃ u, Run b s u q ∧ Preserved s u ∧ ptr u = status q ∧ u.mem = result b s q ∧ Footprint s u q := by

  unfold Run
  split
  · rename_i side
    obtain ⟨x,r1,fx,fp,hx⟩ := first e side
    obtain ⟨y,r2,hy⟩ := encoder e side fx fp hx
    obtain ⟨z,r3,fz,fpz,hz⟩ := middle e hy
    obtain ⟨w,r4,hw⟩ := gossipCall e side fz fpz hz
    obtain ⟨u,last,out⟩ := finishGossip e side hw
    exact ⟨u,⟨x,y,z,w,r1,r2,r3,r4,last⟩,out⟩
  · rename_i side
    obtain ⟨z,r1,fz,fpz,hz⟩ := appFirst e side
    obtain ⟨w,r2,hw⟩ := appCall e side fz fpz hz
    obtain ⟨u,last,out⟩ := finishApp e side hw
    exact ⟨u,⟨z,w,r1,r2,last⟩,out⟩

end Libp2p.StreamPropose.ARM64
