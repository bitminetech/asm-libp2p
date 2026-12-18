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

theorem stepStart (e : Boundary b s q v) : Progress b s q v (.start) := by
  intro ok t w initial
  obtain ⟨rfl,rfl⟩ := initial
  have rd3 := metaRead e (t:={s with mem := pair s}) (widen (paired s) (fun _ h => .inl h)) (atPair e) .peers
  have rd5 := metaRead e (t:={s with mem := pair s}) (widen (paired s) (fun _ h => .inl h)) (atPair e) .peerCount
  have rd6 := metaRead e (t:={s with mem := pair s}) (widen (paired s) (fun _ h => .inl h)) (atPair e) .rows
  have align := spAlignedOf s e.stackAlignment
  have subAlign := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have stack0 := e.stack 0 (by decide)
  have stack1 := e.stack 8 (by decide)
  have imPair := loaded e (widen (paired s) (fun _ h => .inl h))
  have peer0 : peer q 0 = q.peers := by simp [peer]
  have row0 : row q 0 0 = q.rows := by simp [row]
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,frame,pair] at rd3 rd5 rd6 align subAlign stack0 stack1 imPair peer0 row0
  let y := roll b s (code (.start))
  have test : Located b s (code (.start)) ∧
      trace b s (code (.start)) = traceAt b (ptr s) (frame s) q (.start) ∧
      Same s y ∧
      y.readReg64 .x29 = frame s ∧
      y.mem = pair s ∧
      Ready b s q y (.outer 0) := by
    have expanded : traceAt b (ptr s) (frame s) q (.start) = (code (.start)).map (event b (ptr s) (frame s) q 0 0) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,frame,pair,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,
      rd3,rd5,rd6,align,subAlign,stack0,stack1,imPair,peer0,row0,e.start,e.running,e.code]
    all_goals repeat' apply And.intro
    all_goals try
      intro idx hi' n29 n30
      have ne (j : BitVec 5) (lo : j.toNat < 16) : idx ≠ j := by intro h; subst idx; omega
      simp [n29,n30,ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),ne 8#5 (by decide),ne 9#5 (by decide)]
  obtain ⟨loc,tr,same,fp2,mem,rd⟩ := test
  have run : Segment b s (traceAt b (ptr s) (frame s) q (.start)) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,rd⟩
  refine ⟨?_,?_,same.1,fp2,same.2.1,same.2.2.1,fun i _ => same.2.2.2 i⟩
  · rw [mem]; exact Stable.refl _ _
  · rw [mem]; exact atPair e

end Libp2p.ScoreDecay.ARM64
