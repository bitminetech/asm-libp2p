import Proofs.StreamOpenARM64Ranges
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


@[simp] private theorem endFin106 : (106:Fin 111).val = 106 := rfl
@[simp] private theorem endFin107 : (107:Fin 111).val = 107 := rfl
@[simp] private theorem endFin108 : (108:Fin 111).val = 108 := rfl
@[simp] private theorem endFin109 : (109:Fin 111).val = 109 := rfl
@[simp] private theorem endFin110 : (110:Fin 111).val = 110 := rfl

theorem finish (e : CallBoundary b s q) (d : Live s t (b+424)) (mem : t.mem = m)
    (st : Stable (Rest s q) (saved s) m) (x : Word) (value : t.readReg64 .x3 = x) :
    ∃ v, Part b s q finishPath t v ∧ Preserved s v ∧ ptr v = 0 ∧
      v.mem = Memory.write64 m (out s) x ∧ Footprint s v q := by
  have im := loaded e (allChanges st)
  have g1 := (allChanges st).2.1 _ _ ((e.stack 32 (by decide)).1)
  have v1 := keep32 e st
  have g2 := ((allChanges st).2.2.1 _ _).trans (e.outputW)
  have change := st.word (p:=out s) (v:=x) (fun _ h => .inr (.inr (.inl h)))
  have g0 := (grantStack e change 0 (by decide)).1
  have g8 := (grantStack e change 8 (by decide)).1
  have fp := keep0 e change
  have lr := keep8 e change
  have align := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have back : frame s + 208#64 = s.sp := BitVec.sub_add_cancel _ _
  have im1 := loaded e (allChanges change)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr,d.sp] at g1 v1 g2 g0 g8 fp lr align back im im1 value
  let v := roll b t finishPath
  have test : Located b t finishPath ∧ trace b t finishPath = finishPath.map (event b s q) ∧
      v.pc = s.readReg64 .lr ∧ ptr v = 0 ∧ v.mem = Memory.write64 m (out s) x := by
    simp [v,finishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g0,g8,fp,lr,align,back,im,im1,value,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,status,eq⟩ := test
  refine ⟨v,by unfold Part; rw [← tr]; exact loc.run,⟨pc,?_,?_⟩,status,eq,?_⟩
  · have h := congrArg (fun u : State => {u with sp := s.sp}) d.env
    simp [ambient] at h
    simpa [ambient,v,finishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g0,g8,fp,lr,align,back,im,im1,value,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic] using h
  · intro j hj
    by_cases last : j = 31#5
    · subst j; rfl
    by_cases a : j = 29#5
    · subst j; simp [v,finishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g0,g8,fp,lr,align,back,im,im1,value,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
    by_cases c : j = 30#5
    · subst j; simp [v,finishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g0,g8,fp,lr,align,back,im,im1,value,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
    have prev := d.regs j hj a c last
    simp [State.readReg64,RegFile.read,last] at prev
    have ne (k : BitVec 5) (hk : k.toNat < 16) : j ≠ k := by intro w; subst j; omega
    simp [last,a,c,prev,ne 0#5 (by decide),ne 2#5 (by decide),v,finishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g0,g8,fp,lr,align,back,im,im1,value,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · unfold Footprint
    rw [eq]
    exact ⟨(allChanges change).1,(allChanges change).2.2.2⟩

end Libp2p.StreamOpen.ARM64
