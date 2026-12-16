import Proofs.StreamProposeARM64Encoder
namespace Libp2p.StreamPropose.ARM64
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


theorem recover (b : Word) (s : State) (q : Request) :
    (encoded b s q).read64 (frame s+16) = ptr s := by
  unfold encoded
  rw [BitVec.add_assoc (frame s)]
  refine (readApart _ (frame s) 16 48 (by decide) (by decide) _).trans ?_
  refine (readApart _ (frame s) 16 40 (by decide) (by decide) _).trans ?_
  exact (readApart _ (frame s) 16 24 (by decide) (by decide) _).trans (readWordWrite _ _ _)

theorem middle (e : CallBoundary b s q) (h : Encoded b s t q) :
    ∃ u, Segment b t (middleTrace b s) u ∧ Fixed s u ∧ u.readReg64 .x29 = frame s ∧ GossipArgs b s u q := by
  obtain ⟨⟨live,sp,am,regs⟩,pc,fp,mem⟩ := h
  have st := encodedStable b s q
  have im := loaded e (widenLocal st)
  have im1 := loaded e (widenLocal (headerStable b s q))
  have al := spAlignedOf ({s with sp := frame s} : State) (frameAligned e)
  have r0 := st.2.1 _ _ (e.stack 2 (by decide)).1
  have w0 := (st.2.2.1 _ _).trans (e.stack 4 (by decide)).2
  have v0 := recover b s q
  let xs : List (Fin 26) := [11,12,13,14,15,16]
  simp [arg,HeapFree.ARM64.arg,src,ptr,HeapFree.ARM64.ptr,header,State.spAligned,State.readReg64,Reg.x29,Reg.lr,
    RegFile.read,word,BitVec.add_assoc] at im im1 al w0 r0 v0 fp
  have check : Located b t xs ∧ trace b t xs = middleTrace b s ∧ Fixed s (roll b t xs) ∧
      (roll b t xs).readReg64 .x29 = frame s ∧ GossipArgs b s (roll b t xs) q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,word,
      BitVec.add_assoc,GossipArgs,middleTrace,src,header,gsState,
      sp,live,pc,mem,fp,im,im1,al,w0,r0,v0]
    constructor
    · simpa [ambient,sp,live] using am
    intro i hi u v
    simpa [State.readReg64,RegFile.read,smallReg (j:=0#5) hi (by decide),smallReg (j:=1#5) hi (by decide),
      smallReg (j:=2#5) hi (by decide),smallReg (j:=3#5) hi (by decide),smallReg (j:=4#5) hi (by decide),v] using regs i hi u v
  obtain ⟨loc,tr,out⟩ := check
  exact ⟨_,tr ▸ loc.run,out⟩

end Libp2p.StreamPropose.ARM64
