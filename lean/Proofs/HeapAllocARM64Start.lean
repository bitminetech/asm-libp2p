import Proofs.HeapAllocARM64Back
namespace Libp2p.HeapAlloc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 44000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


variable {k j pos : Nat}

theorem runStart (e : CallBoundary b s q) :
    ∃ u, Segment b s (record b s q (.start)) u ∧ Sizing b s u q 6 := by
  let path : List (Fin 61) := [0, 1, 2, 3, 4]
  have req := e.fields.request
  have ar := e.readArg
  have capt := e.fields.capacity
  have cr := (e.slotRights _ (sizeSlot e.valid)).1
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at req ar capt cr
  have all : Located b s path ∧ trace b s path = record b s q (.start) ∧
      Sizing b s (roll b s path) q 6 := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,head,HeapFree.head,req,ar,capt,cr] <;> (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide)])
  obtain ⟨loc,tr,held⟩ := all
  exact ⟨_,tr ▸ loc.run,held⟩

end Libp2p.HeapAlloc.ARM64
