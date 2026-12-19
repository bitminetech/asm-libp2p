import Proofs.ScoreMeshLeaveARM64Memory
namespace Libp2p.ScoreMeshLeave.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem penalty (e : CallBoundary b s q)
    (h0 : enabled q) (h1 : occupied q) (h2 : configured q) (h3 : joined q) (h4 : mature q) (h5 : Binary64.less .arm64 q.deliveries q.threshold = true) :
    ∃ t, Segment b s (events b s q) t ∧ Complete s t q := by
  let path : List (Fin 25) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
  have he : eligible q := by
    exact ⟨⟨h1,h2,h0⟩,h3,h4⟩
  have hc : charge .arm64 q := ⟨he,h5⟩
  have cf : Binary64.less .arm64 q.deliveries q.threshold = true := h5
  have g0 : q.scoring ≠ 0#64 := by simpa [enabled] using h0
  have g1 : q.used ≠ 0#64 := by simpa [occupied] using h1
  have g2 : q.flags.getLsbD 1 = true := by simpa [configured,ScoreDelivery.flag1] using h2
  have g3 : q.member.getLsbD 1 = true := by simpa [joined,ScoreDelivery.flag1] using h3
  have g4 : ¬q.now - q.graft ≤ q.activation := by unfold mature at h4; bv_omega
  have good := afterStore e hc
  simp at g3
  have neg := cf
  unfold Binary64.less at neg
  dsimp only at neg
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := e.fields
  have a0 := e.scoring
  have a1 := e.used
  have a2 := e.flags
  have a3 := e.member
  have a4 := e.now
  have a5 := e.graft
  have a6 := e.activation
  have a7 := e.deliveries
  have a8 := e.threshold
  have a9 := e.failure
  have wr := e.writeFailure
  simp [State.readReg64,RegFile.read,word] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 wr good
  have all : Located b s path ∧ trace b s path = events b s q ∧
      Complete s (roll b s path) q := by
    simp [events,route,path,Complete,ABI,word,retained,trace,Located,roll,scalar,
      mathStep,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,
      State.setMem,State.writeReg64,State.readReg64,State.setPState,State.orFpsr,
      State.readVReg64,State.writeVReg64,State.readVReg128,State.writeVReg128,
      VRegFile.write,VRegFile.read,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,shortTime,
      result,applyUpdate,reference,finalFlags,updated,Binary64.penalty,fpSub64,fpMul64,fpAdd64,
      he,hc,h0,h1,h2,h3,h4,h5,g0,g1,g2,g3,g4,cf,neg,good,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,wr]
    all_goals repeat
      first | apply And.intro | rfl
    all_goals try intro r hr; simp [keepReg r hr 0#5 (by decide),keepReg r hr 4#5 (by decide),keepReg r hr 5#5 (by decide)]
    all_goals try intro r h k; simp [h,k]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ScoreMeshLeave.ARM64
