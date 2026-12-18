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

theorem stepLive (e : Boundary b s q v) (i : Nat) : Progress b s q v (.live i) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨state,peerAt,peers,rowAt⟩ := cur
  have im := loaded e (allChanges d.stable)
  have fp := d.fp
  obtain ⟨hi,h0⟩ := ok
  have nonzero := present e.valid.peers hi
  have rd9 := metaRead e (t:=t) (allChanges d.stable) d.data (.header i hi)
  have rd12 := metaRead e (t:=t) (allChanges d.stable) d.data .topics
  have rd14 := metaRead e (t:=t) (allChanges d.stable) d.data .topicCount
  have atZero := show topic q 0 = q.topics by simp [topic]
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned] at state peerAt peers rowAt pc sp im fp h0 nonzero rd9 rd12 rd14 atZero
  let y := roll b t (code (.live i))
  have test : Located b t (code (.live i)) ∧
      trace b t (code (.live i)) = traceAt b (ptr s) (frame s) q (.live i) ∧
      Same t y ∧
      y.readReg64 .x29 = frame s ∧
      y.mem = t.mem ∧
      Ready b s q y (.inner i 0) := by
    have expanded : traceAt b (ptr s) (frame s) q (.live i) = (code (.live i)).map (event b (ptr s) (frame s) q i 0) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,
      state,peerAt,peers,rowAt,pc,sp,im,fp,h0,nonzero,rd9,rd12,rd14,atZero,d.running]
    all_goals repeat' apply And.intro
    all_goals try
      intro idx hi' n29 n30
      have ne (j : BitVec 5) (lo : j.toNat < 16) : idx ≠ j := by intro h; subst idx; omega
      simp [n29,n30,ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),ne 8#5 (by decide),ne 9#5 (by decide)]
  obtain ⟨loc,tr,same,fp2,mem,rd⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) q (.live i)) y := by
    rw [← tr]
    exact loc.run
  exact ⟨y,⟨y,run,rfl⟩,keep d same fp2 mem,rd⟩

end Libp2p.ScoreDecay.ARM64
