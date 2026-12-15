import Proofs.McDropTailARM64Delete
namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem finish (e : CallBoundary b s q) (h : Resume b s t q) :
    ∃ u, Segment b t (lastTrace b s) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = result b s q ∧ Footprint s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,status,mem,st,fp,lr⟩ := h
  have im := loaded e st
  have al := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have rd0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have rd1 := st.2.1 _ _ (e.stack 1 (by decide)).1
  have pop : frame s + 32#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [ptr,HeapFree.ARM64.ptr,Reg.x29,Reg.lr,State.spAligned,State.readReg64,RegFile.read,word] at rd0 rd1 fp lr al status
  let xs : List (Fin 23) := [21,22]
  have check : Located b t xs ∧ trace b t xs = lastTrace b s ∧ Preserved s (roll b t xs) ∧
      ptr (roll b t xs) = 0 := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,PeerRelease.ARM64.permitted,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Preserved,
      ptr,arg,HeapFree.ARM64.ptr,evalAddrMode,MemWidth.bytes,lastTrace,
      pc,sp,live,im,al,rd0,rd1,pop,fp,lr,status]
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
    ∃ u, Run b s u q ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = result b s q ∧ Footprint s u q := by
  by_cases h : q.used = 0
  · obtain ⟨v,run,hv⟩ := empty e h
    obtain ⟨u,last,out⟩ := finish e hv
    exact ⟨u,⟨v,by rw [if_pos h]; exact run,last⟩,out⟩
  obtain ⟨x,r1,hx⟩ := first e h
  obtain ⟨y,r2,hy⟩ := free e h hx
  obtain ⟨z,r3,hz⟩ := middle e h hy
  obtain ⟨v,r4,hv⟩ := delete e h hz
  obtain ⟨u,last,out⟩ := finish e hv
  exact ⟨u,⟨v,by rw [if_neg h]; exact ⟨x,y,z,r1,r2,r3,r4⟩,last⟩,out⟩

end Libp2p.McDropTail.ARM64
