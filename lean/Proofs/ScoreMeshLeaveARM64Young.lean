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

theorem young (e : CallBoundary b s q)
    (h0 : enabled q) (h1 : occupied q) (h2 : configured q) (h3 : joined q) (h4 : ¬mature q) :
    ∃ t, Segment b s (events b s q) t ∧ Complete s t q := by
  let path : List (Fin 25) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 23, 24]
  have he : ¬eligible q := by
    intro h
    exact h4 h.2.2
  have hc : ¬charge .arm64 q := fun h => he h.1
  have g0 : q.scoring ≠ 0#64 := by simpa [enabled] using h0
  have g1 : q.used ≠ 0#64 := by simpa [occupied] using h1
  have g2 : q.flags.getLsbD 1 = true := by simpa [configured,ScoreDelivery.flag1] using h2
  have g3 : q.member.getLsbD 1 = true := by simpa [joined,ScoreDelivery.flag1] using h3
  have g4 : q.now - q.graft ≤ q.activation := by unfold mature at h4; bv_omega
  simp at g3
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,_,_,_⟩ := e.fields
  have a0 := e.scoring
  have a1 := e.used
  have a2 := e.flags
  have a3 := e.member
  have a4 := e.now
  have a5 := e.graft
  have a6 := e.activation
  simp [State.readReg64,RegFile.read,word] at v0 v1 v2 v3 v4 v5 v6 a0 a1 a2 a3 a4 a5 a6
  have all : Located b s path ∧ trace b s path = events b s q ∧
      Complete s (roll b s path) q := by
    simp [events,route,path,Complete,ABI,word,retained,trace,Located,roll,scalar,
      mathStep,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,
      State.setMem,State.writeReg64,State.readReg64,State.setPState,State.orFpsr,
      State.readVReg64,State.writeVReg64,State.readVReg128,State.writeVReg128,
      VRegFile.write,VRegFile.read,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,shortTime,
      result,applyUpdate,reference,finalFlags,updated,Binary64.penalty,
      he,hc,h0,h1,h2,h3,h4,g0,g1,g2,g3,g4,v0,v1,v2,v3,v4,v5,v6,a0,a1,a2,a3,a4,a5,a6]
    all_goals try intro r hr; simp [keepReg r hr 0#5 (by decide),keepReg r hr 4#5 (by decide),keepReg r hr 5#5 (by decide)]
    all_goals try intro r h k; simp [h,k]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ScoreMeshLeave.ARM64
