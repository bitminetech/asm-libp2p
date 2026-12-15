import Proofs.QFinARM64Segments
import Proofs.QFinReference
import Proofs.OnStreamCloseARM64Ready
import Proofs.PeerEvictARM64Memory
import Proofs.ConnSendCloseReference
namespace Libp2p.QFin.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem stale (e : CallBoundary b s q) (hi : hasKey q) (hm : mapped q) (hl : live q) (hs : ¬same q) :
    ∃ u, Segment b s (visits b s q) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = s.mem := by
  let path : List (Fin 24) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  obtain ⟨ha,coff,mo,soff,field,fields⟩ := e.fields
  have gh := e.handle
  have gc := e.count
  have testI : (Slot.low32 q.id < word q.geom.count) ↔ True := by
    simpa only [iff_true,iff_false] using hi
  have carry (x y : Word) : (AddWithCarry64 x (~~~y) true).2.c = !decide (x < y) :=
    OnStreamClose.ARM64.carry x y
  have gm := e.mapField
  have gi := e.mapIndex hi
  have testM : (idx q < word q.geom.count) ↔ True := by
    simpa only [iff_true,iff_false] using hm
  have ix := field hi
  obtain ⟨he,hb⟩ := fields hi hm
  have gs := e.startField
  have gr := e.header hi hm
  have testL : (Slot.high32 q.header = 0) ↔ False := by
    simpa [live] using hl
  have gb := e.streamID hi hm
  have testS : (q.bound = q.id) ↔ False := by
    simpa only [iff_true,iff_false] using hs
  simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,word,BitVec.ofNat_add,record,QFin.entry,key,token,idx] at ha coff gh gc testI mo gm gi testM ix soff he gs gr testL hb gb testS
  have all : Located b s path ∧ trace b s path = visits b s q ∧
      Preserved s (roll b s path) ∧ ptr (roll b s path) = 0 ∧ (roll b s path).mem = s.mem := by
    simp [visits,route,path,Ready,word,BitVec.ofNat_add,record,QFin.entry,key,token,idx,Preserved,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,logic,
      hi,hm,hl,hs,ha,coff,gh,gc,testI,mo,gm,gi,testM,ix,soff,he,gs,gr,testL,hb,gb,testS,carry,zOf,BitVec.add_comm (word q.geom.start)] <;> (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)])
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.QFin.ARM64
