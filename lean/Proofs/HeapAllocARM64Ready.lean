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

theorem runReady (e : CallBoundary b s q) (lo : 6 ≤ k) (hi : k ≤ q.top) (yes : fits q k)
    (start : Sizing b s t q k) :
    ∃ u, Segment b t (record b s q (.ready k)) u ∧ Seeking b s u q k k := by
  let path : List (Fin 61) := [5, 6, 7, 8, 9, 14]
  obtain ⟨⟨⟨pc,live,⟨am,regs⟩⟩,state,size,order,width,hd,cap⟩,dst,mem0⟩ := start
  have cmp0 := hiFalse hi e.valid
  have cmp1 := (fitsBit e.valid lo hi).mpr yes
  replace cmp0 : ¬((word q.capacity).toNat ≤ (word (2^k)).toNat ∧ ¬word (2^k) = word q.capacity) := by simp at cmp0; exact fun h => h.2 (cmp0 h.1)
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc live am state size order width hd cap dst mem0 cmp0 cmp1
  have all : Located b t path ∧ trace b t path = record b s q (.ready k) ∧
      Seeking b s (roll b t path) q k k := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,pc,live,am,state,size,order,width,hd,cap,dst,mem0,cmp0,cmp1] <;> (intro i hi; have g := regs i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held⟩ := all
  exact ⟨_,tr ▸ loc.run,held⟩

end Libp2p.HeapAlloc.ARM64
