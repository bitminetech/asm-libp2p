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

theorem stepDisabled (e : Boundary b s q v) (i j : Nat) : Progress b s q v (.disabled i j) := by
  intro ok t w initial
  obtain ⟨d,pc,sp,cur⟩ := initial
  obtain ⟨⟨state,peerAt,peers,rowAt⟩,topicAt,topics⟩ := cur
  have im := loaded e (allChanges d.stable)
  have fp := d.fp
  obtain ⟨hi,hj,h0,h1,h2⟩ := ok
  have nonzero := present e.valid.topics hj
  have rd16 := metaRead e (t:=t) (allChanges d.stable) d.data (.used j hj)
  have rd18 := metaRead e (t:=t) (allChanges d.stable) d.data (.flags j hj)
  have rd21 := metaRead e (t:=t) (allChanges d.stable) d.data .scoring
  simp [word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned] at topicAt topics state peerAt peers rowAt pc sp im fp h0 h1 h2 nonzero rd16 rd18 rd21
  let y := roll b t (code (.disabled i j))
  have test : Located b t (code (.disabled i j)) ∧
      trace b t (code (.disabled i j)) = traceAt b (ptr s) (frame s) q (.disabled i j) ∧
      Same t y ∧
      y.readReg64 .x29 = frame s ∧
      y.mem = t.mem ∧
      Ready b s q y (.next i j) := by
    have expanded : traceAt b (ptr s) (frame s) q (.disabled i j) = (code (.disabled i j)).map (event b (ptr s) (frame s) q 0 j) := rfl
    rw [expanded]
    simp [y,code,event,trace,Located,roll,Same,Ready,registers,cursor,Prepared,behaviour,Preserved,word,ptr,view,location,Edge.src,Edge.dst,resume,decayBase,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,
      topicAt,topics,state,peerAt,peers,rowAt,pc,sp,im,fp,h0,h1,h2,nonzero,rd16,rd18,rd21,d.running]
    all_goals repeat' apply And.intro
    all_goals try
      intro idx hi' n29 n30
      have ne (j : BitVec 5) (lo : j.toNat < 16) : idx ≠ j := by intro h; subst idx; omega
      simp [n29,n30,ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),ne 8#5 (by decide),ne 9#5 (by decide)]
  obtain ⟨loc,tr,same,fp2,mem,rd⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) q (.disabled i j)) y := by
    rw [← tr]
    exact loc.run
  exact ⟨y,⟨y,run,rfl⟩,keep d same fp2 mem,rd⟩

end Libp2p.ScoreDecay.ARM64
