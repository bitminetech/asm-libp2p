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

theorem runAdvance (e : CallBoundary b s q) (lo : 6 ≤ j) (le : j ≤ k) (hi : k < q.top) (empty : q.first k = none)
    (start : Seeking b s t q j k) :
    ∃ u, Segment b t (record b s q (.advance k)) u ∧ Seeking b s u q j (k+1) := by
  let path : List (Fin 61) := [15, 16, 17, 18, 19, 20, 21, 22, 23]
  obtain ⟨⟨⟨pc,live,⟨am,regs⟩⟩,state,size,order,width,hd,cap⟩,dst,mem0⟩ := start
  have hd0 := e.fields.first k (Nat.le_trans lo le) (Nat.le_of_lt hi)
  rw [empty] at hd0
  change _ = -1#64 at hd0
  have hr := (e.slotRights _ (headSlot e.valid (Nat.le_of_lt hi))).1
  have cmp0 : word (2^k) ≠ word q.capacity := Ne.symm (widthsNe hi (Nat.le_trans e.valid.upper (by decide)))
  have nxt := nextHead k
  have wid := nextWidth k
  have ord := incOrder k
  have cmn (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = -1#64) := nilFlag x
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc live am state size order width hd cap dst mem0 hd0 hr cmp0 nxt wid ord
  have all : Located b t path ∧ trace b t path = record b s q (.advance k) ∧
      Seeking b s (roll b t path) q j (k+1) := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,cmn,pc,live,am,state,size,order,width,hd,cap,dst,mem0,hd0,hr,cmp0,nxt,wid,ord] <;> (intro i hi; have g := regs i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held⟩ := all
  exact ⟨_,tr ▸ loc.run,held⟩

end Libp2p.HeapAlloc.ARM64
