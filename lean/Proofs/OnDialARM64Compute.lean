import Proofs.OnDialARM64Copy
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



def computePath : List (Fin 81) := [62,63,64]

theorem runCompute (e : CallBoundary b s q) (d : Live s t (b+248)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q))
    (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q - word (OnDial.start q)) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r1 : t.readReg64 .x1 = arg s) (r9 : t.readReg64 .x9 = header q) (r10 : t.readReg64 .x10 = 0x1b1fb1fb2#64) (nz : offset q ≠ 0) :
    ∃ u, Part b s q (computePath) t u ∧ Live s u (b+260) ∧ u.mem = configured b s q ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = handle q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x1 = arg s := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  have pack := encode e.valid nz
  unfold Handle.machineValue at pack
  have bits (input : Word) :
      (input >>> (5 : Nat)) &&& 0xffffffff#64 =
        (input.extractLsb' 5 32).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [show 0xffffffff#64 = (BitVec.allOnes 32).setWidth 64 from rfl]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases small : i < 32 <;> simp [small]
  simp [dial,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r2 r3 r4 r5 r1 r9 r10 pack
  let path := computePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+260) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = configured b s q ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = handle q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x1 = arg s := by
    simp [path,computePath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r3,r4,r5,r1,r9,r10,pack,dial,bits]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part AtIndex
    rw [← show trace b t (computePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,computePath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r3,r4,r5,r1,r9,r10,pack,dial,bits]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,computePath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r3,r4,r5,r1,r9,r10,pack,dial,bits]



end Libp2p.OnDial.ARM64
