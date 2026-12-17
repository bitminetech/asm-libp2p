import Proofs.OnDialARM64Initial
namespace Libp2p.OnDial.ARM64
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



theorem resume (e : CallBoundary b s q) (d : Live s t (b+48)) (mem : t.mem = allocated b s q)
    (h : Stable (Core s q) (ins s) (allocated b s q))
    (v : View Memory.read64 (ptr s) (frame s+56) q.allocation (allocated b s q) (word (OnDial.start q))) :
    ∃ u, Part b s q (resumePath) t u ∧ Live s u (if offset q = 0#64 then b+88 else b+128) ∧ u.mem = allocated b s q ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x7 = q.token := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have hst := extend h
  have delta := allChanges hst
  have im := loaded e delta
  have size := (actionBounds e.valid).1
  have c := (actionRead e h 16 (by omega)).trans e.fields.count
  have z : Memory.read64 (allocated b s q) (out s) = word q.size := by
    simpa [word] using (actionRead e h 0 (by omega)).trans (show Memory.read64 s.mem (out s+word 0) = word q.size by simpa [word] using e.fields.size)
  have token := (eventRead e hst 16 (by decide)).trans e.fields.token
  have val : Memory.read64 (allocated b s q) (frame s+56) = offset q := v.1
  have space := available e.valid
  have k16 := keep16 e hst
  have k24 := keep24 e hst
  have k32 := keep32 e hst
  have g16 := delta.2.1 _ _ (e.stack 16 (by decide)).1
  have g24 := delta.2.1 _ _ (e.stack 24 (by decide)).1
  have g32 := delta.2.1 _ _ (e.stack 32 (by decide)).1
  have g56 := delta.2.1 _ _ (e.stack 56 (by decide)).1
  have gt := delta.2.1 _ _ (e.eventR 16 (by decide))
  have gs := delta.2.1 _ _ (e.actions 0 (by omega)).1
  have gc := delta.2.1 _ _ (e.actions 16 (by omega)).1

  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im c z token val space k16 k24 k32 g16 g24 g32 g56 gt gs gc
  let path := resumePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if offset q = 0#64 then b+88 else b+128) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = allocated b s q ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x7 = q.token := by
    by_cases hz : offset q = 0#64 <;> simp [path,resumePath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,c,z,token,val,space,k16,k24,k32,g16,g24,g32,g56,gt,gs,gc,cursor,hz]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part AtIndex
    rw [← show trace b t (resumePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : offset q = 0#64 <;> simp [ambient,path,resumePath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,c,z,token,val,space,k16,k24,k32,g16,g24,g32,g56,gt,gs,gc,cursor,hz]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : offset q = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,resumePath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,c,z,token,val,space,k16,k24,k32,g16,g24,g32,g56,gt,gs,gc,cursor,hz]


end Libp2p.OnDial.ARM64
