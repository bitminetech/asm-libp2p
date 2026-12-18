import Proofs.OnPartialSendARM64Calls
import Proofs.OnPartialSendARM64Slot
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem loadedAll (e : CallBoundary b s q) (st : Stable (allBytes s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.protectedCode _ hx).1 ⟨j,rfl⟩))


theorem sendArgs (e : CallBoundary b s q) (d : Live s t (b+212)) (mem : t.mem = ready s q) (src : arg t = descriptor (arg s) q) :
    ∃ u, Part b s q (sendPath) t u ∧ Live s u (b+27184) ∧ u.mem = passed s q ∧ ptr u = ptr s ∧ arg u = descriptor (arg s) q ∧ out u = out s ∧ u.readReg64 .lr = b+232 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have st := restStack (readySafe s q) q
  have im := loaded e (allChanges st)
  have g56 := (grantStack e st 56 (by decide)).1
  have dest := (allChanges st).2.2.1 _ _ |>.trans (e.destR)
  have off := slotRead s q
  have safe := thenWrite (widen (allChanges st) (Q:=allBytes s q) (fun _ h => .inl h)) (widen (submitSafe s q) (fun _ h => .inr (.inl h)))
  have im2 := loadedAll e safe
  have use16 := (keptSlot e 16 (by decide)).trans (by simpa [word] using keep16 e st : _ = ptr s)
  have g16 := safe.2.1 _ _ (e.stack 16 (by decide)).1
  have use32 := (keptSlot e 32 (by decide)).trans (by simpa [word] using keep32 e st : _ = out s)
  have g32 := safe.2.1 _ _ (e.stack 32 (by decide)).1
  simp [submitted,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im g56 dest off src im2 use16 g16 use32 g32
  let path := sendPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+27184) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = passed s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = descriptor (arg s) q ∧ out (roll b t path) = out s ∧ (roll b t path).readReg64 .lr = b+232 := by
    simp [path,sendPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,g56,dest,off,src,im2,use16,g16,use32,g32,passed,submitted]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (sendPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,sendPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,g56,dest,off,src,im2,use16,g16,use32,g32,passed,submitted]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,sendPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,g56,dest,off,src,im2,use16,g16,use32,g32,passed,submitted]

theorem sendCall (e : CallBoundary b s q) (d : Live s t (b+212)) (mem : t.mem = ready s q) (src : arg t = descriptor (arg s) q)
    {f : Bool} (sel : selection q = some f) :
    ∃ u, Part b s q sendPath t u ∧ Held s u ∧
      AtCall s u (b+27184) (b+232) (ptr s) (arg s+offset f) (passed s q) ∧ out u = out s := by
  obtain ⟨u,part,h,memory,state,input,output,retEq⟩ := sendArgs e d mem src
  rw [descriptor,descriptor_selected sel] at input
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩,output⟩

end Libp2p.OnPartialSend.ARM64
