import Proofs.ConnProposeMuxerARM64Memory
namespace Libp2p.ConnProposeMuxer.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem full (e : CallBoundary b s q) (hf : ¬fits q) :
    ∃ u, Segment b s (start b s q) u ∧ Preserved s u ∧ ptr u = 1 ∧ u.mem = s.mem := by
  let path : List (Fin 29) := [0, 1, 2, 25, 26]
  obtain ⟨us,fl,mux,_⟩ := e.fields
  have cap := capacity e.valid
  have gu := e.used
  simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,word] at us fl mux gu cap
  have all : Located b s path ∧ trace b s path = start b s q ∧
      Preserved s (roll b s path) ∧ ptr (roll b s path) = 1 ∧ (roll b s path).mem = s.mem := by
    simp [start,path,Cursor,word,Preserved,Kept,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,logic,
      hf,us,fl,mux,gu,cap] <;> (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide)])
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ConnProposeMuxer.ARM64
