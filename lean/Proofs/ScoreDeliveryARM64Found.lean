import Proofs.ScoreDeliveryARM64Segments
import Proofs.ScoreDeliveryReference
import Proofs.OnStreamCloseARM64Ready
import Proofs.PeerEvictARM64Memory
namespace Libp2p.ScoreDelivery.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem found (e : CallBoundary b s q) (hsc : enabled q) (hu : occupied q) (hf : configured q) :
    ∃ u, Segment b s (visits b s q) u ∧ Ready b s u q := by
  let path : List (Fin 38) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  obtain ⟨peer,topic,ft,sc,st,cnt,mt,us,fl,_⟩ := e.fields
  have gt := e.topic
  have gc := e.scoring
  have testS : (q.scoring = 0#64) ↔ False := by
    simpa [enabled] using hsc
  have gs := e.startField
  have gu := e.used
  have testU : (q.used = 0#64) ↔ False := by
    simpa [occupied] using hu
  have gf := e.flags
  have testF : (q.flags &&& 2#64 = 0#64) ↔ False := by
    simpa [configured] using hf
  have bit : q.flags.getLsbD 1 = true := by
    apply Bool.eq_iff_iff.mpr
    rw [← flag1]
    simp [testF]
  have gp := e.peer
  have gn := e.count
  have gm := e.matrix
  have gt1 := e.first
  simp [ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,word,BitVec.ofNat_add,topicSlot,cell] at topic sc gt gc testS st us gs gu testU fl gf testF bit peer cnt mt gp gn gm gt1 ft
  have all : Located b s path ∧ trace b s path = visits b s q ∧
      Ready b s (roll b s path) q := by
    simp [visits,route,path,Ready,word,BitVec.ofNat_add,topicSlot,cell,Preserved,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,logic,
      hsc,hu,hf,topic,sc,gt,gc,testS,st,us,gs,gu,testU,fl,gf,testF,bit,peer,cnt,mt,gp,gn,gm,gt1,ft,BitVec.add_comm (word q.start),BitVec.add_comm (word q.topic),BitVec.add_comm (word q.matrix)] <;> (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)])
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ScoreDelivery.ARM64
