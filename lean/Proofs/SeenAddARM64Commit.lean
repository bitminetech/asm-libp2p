import Proofs.SeenAddARM64Record
namespace Libp2p.SeenAdd.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


def commitPath : List (Fin 63) := [56, 57, 58, 59]

def advanced (b : Word) (s : State) (q : Request) := Memory.write64 (filled b s q) (ptr s+1528) (word (nextHead q))

theorem advancePlan (e : CallBoundary b s q) :
    Stable (Rest s q) (ins s) (advanced b s q) := by
  apply Stable.word ((filledPlan e).rest e)
  intro _ h
  exact .inl (subrange 1528 (by have := e.valid.header;omega) h)

theorem resultEq (b : Word) (s : State) (q : Request) : result b s q =
    Memory.write64 (advanced b s q) (ptr s+1536) (word (remaining q+1)) := by
  simp only [result,reference,publish,advanced,filled,returned,indexed,removed,id,ite_self]

theorem resultPlan (e : CallBoundary b s q) : Stable (Rest s q) (ins s) (result b s q) := by
  rw [resultEq]
  apply Stable.word (advancePlan e)
  intro _ h
  exact .inl (subrange 1536 (by have := e.valid.header;omega) h)

theorem countRead (e : CallBoundary b s q) :
    Memory.read64 (advanced b s q) (ptr s+1536) = word (remaining q) := by
  refine Eq.trans ?_ ((filledPlan e).count e)
  have ch : Stable (Contains (ptr s+1528) 8) (filled b s q) (advanced b s q) :=
    (Stable.refl _ _).word (fun _ a => a)
  apply ch.read64
  rintro j hj ⟨⟨k,hk⟩,eq⟩
  change ptr s+1536+word j = ptr s+1528+word k at eq
  unfold word at eq
  bv_omega

theorem commit (e : CallBoundary b s q) (d : Live s t (b+224)) (mem : t.mem = filled b s q)
    (st : ptr t = ptr s) (head : t.readReg64 .x3 = word (nextHead q)) :
    ∃ u, Part b s q (commitPath) t u ∧ Live s u (b+240) ∧ u.mem = result b s q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have ch := allChanges ((filledPlan e).rest e)
  have ch' := allChanges (advancePlan e)
  have im := loaded e ch
  have im' := loaded e ch'
  have count := countRead e
  have w1 := (ch.2.2.1 _ _).trans (e.stateRights 1528 (by have := e.valid.header; omega)).2
  have w2 := (ch'.2.2.1 _ _).trans (e.stateRights 1536 (by have := e.valid.header; omega)).2
  have r2 := ch'.2.1 _ _ (e.stateRights 1536 (by have := e.valid.header; omega)).1
  unfold advanced at count im' r2 w2
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a st head im im' count r2 w1 w2
  let path := commitPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+240) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = result b s q := by
    simp [path,commitPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,head,im,im',count,r2,w1,w2,resultEq,advanced,BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1#64 from rfl]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (commitPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,commitPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,head,im,im',count,r2,w1,w2,resultEq,advanced,BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1#64 from rfl]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,commitPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,st,head,im,im',count,r2,w1,w2,resultEq,advanced,BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1#64 from rfl]


end Libp2p.SeenAdd.ARM64
