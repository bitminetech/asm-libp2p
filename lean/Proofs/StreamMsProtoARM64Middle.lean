import Proofs.StreamMsProtoARM64Encoder
namespace Libp2p.StreamMsProto.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}
open StreamQueue (Bytes Clear)
open StreamQueue.ARM64 (self weaken keep wordStable byteStable)


theorem middle (e : CallBoundary b s q) (h : Encoded b s t q) :
    ∃ u, Segment b t (middleTrace b s) u ∧ Fixed s u ∧ u.readReg64 .x29 = frame s ∧ QueueArgs b s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,fp,mem⟩ := h
  have st := encLocal s e.valid
  have im := loaded e (widenLocal st)
  have im1 := loaded e (widenLocal (hdrStable s e.valid))
  have im2 := loaded e (widenLocal (packedStable s e.valid))
  have al := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have r0 := st.2.1 _ _ (e.stack 2 (by decide)).1
  have r1 := st.2.1 _ _ (e.stack 3 (by decide)).1
  have r2 := st.2.1 _ _ (e.stack 6 (by decide)).1
  have w0 := (st.2.2.1 _ _).trans (e.stack 4 (by decide)).2
  have w1 := (st.2.2.1 _ _).trans (e.stack 5 (by decide)).2
  have w2 := ((hdrStable s e.valid).2.2.1 _ _).trans (e.stack 6 (by decide)).2
  obtain ⟨v0,v1⟩ := recover s e.valid
  have v2 := (encRead s e.valid).1
  have ready := headerReady s e.valid
  let xs : List (Fin 21) := [12,13,14,15,16,17,18]
  simp [arg,HeapFree.ARM64.arg,src,ptr,HeapFree.ARM64.ptr,header,prepared,State.spAligned,State.readReg64,Reg.x29,Reg.lr,
    RegFile.read,word,BitVec.add_assoc] at im im1 im2 al w0 w1 w2 r0 r1 r2 v0 v1 v2 ready fp
  have check : Located b t xs ∧ trace b t xs = middleTrace b s ∧ Fixed s (roll b t xs) ∧
      (roll b t xs).readReg64 .x29 = frame s ∧ QueueArgs b s (roll b t xs) q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,word,
      BitVec.add_assoc,QueueArgs,middleTrace,src,header,prepared,
      sp,live,pc,mem,fp,im,im1,im2,al,w0,w1,w2,r0,r1,r2,v0,v1,v2,ready]
    refine ⟨⟨?_,?_⟩,ready.2.2.2⟩
    · simpa [ambient,sp,live] using am
    intro i hi u v
    simpa [State.readReg64,RegFile.read,smallReg (j:=0#5) hi (by decide),smallReg (j:=1#5) hi (by decide),
      smallReg (j:=2#5) hi (by decide),smallReg (j:=3#5) hi (by decide),smallReg (j:=4#5) hi (by decide),v] using regs i hi u v
  obtain ⟨loc,tr,out⟩ := check
  exact ⟨_,tr ▸ loc.run,out⟩

end Libp2p.StreamMsProto.ARM64
