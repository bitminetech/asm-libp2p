import Proofs.ConnNewARM64Start
namespace Libp2p.ConnNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem grantStack (e : CallBoundary b s q) (st : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 80) :
    m.canRead (frame s+word i) 8 = true ∧ m.canWrite (frame s+word i) 8 = true :=
  ⟨(allChanges st).2.1 _ _ (e.stack i hi).1, ((allChanges st).2.2.1 _ _).trans (e.stack i hi).2⟩


def Args (s t : State) (q : Request) :=
  ptr t = ptr s ∧ arg t = arg s ∧ t.readReg64 .x3 = slot q

def resume (b : Word) (q : Request) :=
  if slot q = 0 then b+208 else if quic q = 0 then b+76 else b+152

theorem checkedValue (s : State) (q : Request) : (checked s q).read64 (out s) = slot q :=
  reserveOut Memory.write64 Memory.read64 (fun m => readWordWrite m _) _

theorem selectSlot (e : CallBoundary b s q) (d : Live s t (b+48)) (mem : t.mem = checked s q) :
    ∃ u, Part b s q (selectPath q) t u ∧ Live s u (resume b q) ∧ u.mem = checked s q ∧ (slot q ≠ 0 → Args s u q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have st := slotRest e.valid s
  have im := loaded e (allChanges st)
  have r16 := (grantStack e st 16 (by decide)).1
  have r24 := (grantStack e st 24 (by decide)).1
  have r32 := (grantStack e st 32 (by decide)).1
  have x := keep16 e st
  have y := keep24 e st
  have z := keep32 e st
  have g := (allChanges st).2.1 _ _ e.resultRights.1
  have fg := (allChanges st).2.1 _ _ e.flagsR
  have f := readArg e st 0 (by decide)
  simp [word,e.fields.flags] at f
  have value := checkedValue s q
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r16 r24 r32 x y z g fg f value
  let path := selectPath q
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = resume b q ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = checked s q ∧ (slot q ≠ 0 → Args s (roll b t path) q) := by
    by_cases nz : slot q = 0#64 <;> by_cases qu : quic q = 0#64 <;> simp [path,selectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,im,r16,r24,r32,x,y,z,g,fg,f,value,resume,Args,nz,qu]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (selectPath q) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases nz : slot q = 0#64 <;> by_cases qu : quic q = 0#64 <;> simp [ambient,path,selectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,im,r16,r24,r32,x,y,z,g,fg,f,value,resume,Args,nz,qu]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases nz : slot q = 0#64 <;> by_cases qu : quic q = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),
      path,selectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,im,r16,r24,r32,x,y,z,g,fg,f,value,resume,Args,nz,qu]


end Libp2p.ConnNew.ARM64
