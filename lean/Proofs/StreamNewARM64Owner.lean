import Proofs.StreamNewARM64Select
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem extract_value (input : Word) :
    (input >>> 5) &&& 0xffffffff#64 = (input.extractLsb' 5 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show 0xffffffff#64 = (BitVec.allOnes 32).setWidth 64 from rfl]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases small : i < 32 <;> simp [small]

def ownerBasePath : List (Fin 68) := [21,22,23,24,25,26]

theorem ownerBase (e : CallBoundary b s q) (d : Live s t (b+84))
    (mem : t.mem = checked s q) (args : Args s t q) :
    ∃ u, Part b s q (ownerBasePath) t u ∧ Live s u (b+108) ∧ u.mem = checked s q ∧
      u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x3 = slot q ∧
      u.readReg64 .x6 = ptr s+slot q ∧ u.readReg64 .x7 = ptr s+conn q ∧
      u.readReg64 .x4 = conn q - word q.connections := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  unfold Args at args
  have st := slotRest e.valid s
  have im := loaded e (allChanges st)
  have x := keep16 e st
  have y := keep24 e st
  have arg0 := readArg e st 0 (by decide)
  simp [word,e.fields.connection] at arg0
  have hi : 1296+8 ≤ q.streams.offset := by have := ownerRange e.valid; omega
  have base := (slotFixed e 1296 hi).trans e.fields.base
  have sr := (e.stateRights 1296 (fixed e.valid hi)).1
  have g0 := (grantStack e st 16 (by decide)).1
  have g1 := (grantStack e st 24 (by decide)).1
  have g2 := (allChanges st).2.1 _ _ e.flagsR
  have g3 := (allChanges st).2.1 _ _ sr
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a args im x y arg0 base g0 g1 g2 g3
  let path := ownerBasePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+108 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = checked s q ∧
      (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x3 = slot q ∧
      (roll b t path).readReg64 .x6 = ptr s+slot q ∧ (roll b t path).readReg64 .x7 = ptr s+conn q ∧
      (roll b t path).readReg64 .x4 = conn q - word q.connections := by
    simp [path,ownerBasePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,args,im,x,y,arg0,base,g0,g1,g2,g3]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (ownerBasePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,ownerBasePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,args,im,x,y,arg0,base,g0,g1,g2,g3]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,ownerBasePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,args,im,x,y,arg0,base,g0,g1,g2,g3]


end Libp2p.StreamNew.ARM64
