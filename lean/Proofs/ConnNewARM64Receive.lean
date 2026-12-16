import Proofs.ConnNewARM64Reads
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

def pending (s : State) (q : Request) :=
  let a := buffer s q (checked s q)
  if rx q = 0 then (a.write64 (ptr s+slot q) (header q &&& 0xffffffff)).write64 (out s) 0
  else a.write64 (ptr s+slot q+128) (rx q)

theorem rowRest (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 1680) (x : Word) :
    Stable (Rest s q) (saved s) (m.write64 (ptr s+slot q+word i) x) :=
  h.word (fun _ a => .inr (.inl (rowWord e.valid nz s i hi a)))

theorem rowGrant (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 1680) :
    m.canRead (ptr s+slot q+word i) 8 = true ∧ m.canWrite (ptr s+slot q+word i) 8 = true := by
  rw [rowAddress]
  have g := e.stateRights _ (rowFit e.valid nz hi)
  exact ⟨(allChanges h).2.1 _ _ g.1,((allChanges h).2.2.1 _ _).trans g.2⟩

theorem pendingRest (e : CallBoundary b s q) (nz : slot q ≠ 0) :
    Stable (Rest s q) (saved s) (pending s q) := by
  have h := heapRest e.valid s
  unfold pending
  dsimp only
  split
  · have w := rowRest e h nz 0 (by decide) (header q &&& 0xffffffff)
    simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at w
    exact w.word (fun _ a => .inr (.inr a))
  · exact rowRest e h nz 128 (by decide) _

theorem receiveHeap (e : CallBoundary b s q) (d : Live s t (b+100))
    (mem : t.mem = buffer s q (checked s q)) (nz : slot q ≠ 0) :
    ∃ u, Part b s q (receivePath q) t u ∧ Live s u ((if rx q = 0 then b+208 else b+152)) ∧ u.mem = pending s q ∧ (rx q ≠ 0 → Args s u q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h := heapRest e.valid s
  have im := loaded e (allChanges h)
  have r16 := (grantStack e h 16 (by decide)).1
  have r24 := (grantStack e h 24 (by decide)).1
  have r32 := (grantStack e h 32 (by decide)).1
  have r72 := (grantStack e h 72 (by decide)).1
  have x := keep16 e h
  have y := keep24 e h
  have z := keep32 e h
  have g := (allChanges h).2.1 _ _ e.resultRights.1
  have value := heapSlot e
  have val72 := heapValue (m:=checked s q) e
  have hv := heapHeader e nz
  have rg := rowGrant e h nz 0 (by decide)
  have wg := (rowGrant e h nz 128 (by decide)).2
  have w := rowRest e h nz 0 (by decide) (header q &&& 0xffffffff)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at w
  have im1 := loaded e (allChanges w)
  have wg1 := ((allChanges w).2.2.1 _ _).trans e.resultRights.2
  have w' := w.word (p:=out s) (v:=0) (fun _ a => .inr (.inr a))
  have im2 := loaded e (allChanges w')
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im im1 im2 r16 r24 r32 r72 x y z g value val72 hv rg wg wg1
  let path := receivePath q
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if rx q = 0 then b+208 else b+152) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = pending s q ∧ (rx q ≠ 0 → Args s (roll b t path) q) := by
    by_cases hr : rx q = 0#64 <;> simp [path,receivePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,im,im1,im2,r16,r24,r32,r72,x,y,z,g,value,val72,hv,rg,wg,wg1,pending,Args,hr]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (receivePath q) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hr : rx q = 0#64 <;> simp [ambient,path,receivePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,im,im1,im2,r16,r24,r32,r72,x,y,z,g,value,val72,hv,rg,wg,wg1,pending,Args,hr]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hr : rx q = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),
      path,receivePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,
      show q.flags &&& 1024#64 = quic q from rfl,
      a,im,im1,im2,r16,r24,r32,r72,x,y,z,g,value,val72,hv,rg,wg,wg1,pending,Args,hr]


end Libp2p.ConnNew.ARM64
