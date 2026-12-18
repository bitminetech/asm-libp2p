import Proofs.ScoreDecayARM64Carry
namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {v w : Store} {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem stepExit (e : Boundary b s q v) : Progress b s q v (.exit) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨state,peerAt,peers,rowAt⟩ := cur
  have im := loaded e (allChanges d.stable)
  have fp := d.fp
  have align := spAlignedOf s e.stackAlignment
  have subAlign := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have pairKeep := preservedPair e d.stable
  have stack0 := (allChanges d.stable).2.1 _ _ (e.stack 0 (by decide)).1
  have stack8 := (allChanges d.stable).2.1 _ _ (e.stack 8 (by decide)).1
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,frame,pair] at state peerAt peers rowAt pc sp im fp align subAlign pairKeep stack0 stack8
  let y := roll b t (code (.exit))
  have test : Located b t (code (.exit)) ∧
      trace b t (code (.exit)) = traceAt b (ptr s) (frame s) q (.exit) ∧
      y.mem = t.mem ∧
      y.readReg64 .x0 = 0 ∧
      Preserved s y := by
    have expanded : traceAt b (ptr s) (frame s) q (.exit) = (code (.exit)).map (event b (ptr s) (frame s) q 0 0) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,frame,pair,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,
      state,peerAt,peers,rowAt,pc,sp,im,fp,align,subAlign,pairKeep,stack0,stack8,d.running]
    refine ⟨d.output,?_,?_⟩
    · intro i hi
      by_cases h : i = 29#5
      · subst i; simp
      by_cases l : i = 30#5
      · subst i; simp
      have ne : i ≠ 0#5 := by intro g; subst i; contradiction
      simpa [State.readReg64,RegFile.read,h,l,ne] using d.kept i hi h l
    · intro i a b c g
      exact d.vectors i (by simp [a,b,c,g])
  obtain ⟨loc,tr,mem,rv,abi⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) q (.exit)) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,rv,abi,?_,?_⟩
  · unfold Footprint; rw [mem]; exact foot d
  · rw [mem]; exact d.data

end Libp2p.ScoreDecay.ARM64
