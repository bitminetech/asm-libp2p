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

theorem runFinish (e : CallBoundary b s q) (block : Block q k pos)
    (start : Splitting b s t q k k pos) :
    ∃ u, Segment b t (record b s q (.finish k pos)) u ∧ Done s u q ∧
      u.mem = applyEdits Memory.write64 (ptr s) (out s) t.mem (edits q (.finish k pos)) := by
  let path : List (Fin 61) := [37, 38, 52, 53, 54, 55, 56, 57]
  obtain ⟨⟨⟨pc,live,⟨am,regs⟩⟩,state,size,order,width,hd,cap⟩,pp,blk,before⟩ := start
  obtain ⟨slot,_,_,off⟩ := blockSlots e.valid block
  have after := Before.store e.valid before slot (by omega) (word k)
  have wh := intactStore after.1 (usageSlot e.valid) (word (q.used+2^k))
  have im0 := loaded e before.1
  have im1 := loaded e after.1
  have used := after.2
  have sum : word q.used + word (2^k) = word (q.used+2^k) := (BitVec.ofNat_add ..).symm
  have gw := (before.1.2.2.1 _ _).trans (e.slotRights _ slot).2
  have gr := after.1.2.1 _ _ (e.slotRights _ (usageSlot e.valid)).1
  have gu := (after.1.2.2.1 _ _).trans (e.slotRights _ (usageSlot e.valid)).2
  have im2 := loaded e wh
  have lr := regs 30#5 (by decide)
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc live am state size order width hd cap pp blk im0 im1 used sum gw gr gu im2 lr
  have all : Located b t path ∧ trace b t path = record b s q (.finish k pos) ∧
      (Preserved s (roll b t path) ∧ ptr (roll b t path) = 0) ∧ (roll b t path).mem = Memory.write64 (Memory.write64 t.mem (ptr s+word (q.start+pos)) (word k)) (ptr s+1976) (word (q.used+2^k)) := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,pc,live,am,state,size,order,width,hd,cap,pp,blk,im0,im1,used,sum,gw,gr,gu,im2,lr] <;> (intro i hi; have g := regs i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run,⟨held.1,held.2,by rw [mem]; exact wh⟩,?_⟩
  rw [mem]
  rfl

end Libp2p.HeapAlloc.ARM64
