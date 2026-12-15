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

theorem runSplit (e : CallBoundary b s q) (lo : 6 ≤ j) (le : j ≤ k)
    (block : Block q (k+1) pos) (start : Splitting b s t q j (k+1) pos) :
    ∃ u, Segment b t (record b s q (.split k pos)) u ∧ Splitting b s u q j k pos ∧
      u.mem = applyEdits Memory.write64 (ptr s) (out s) t.mem (edits q (.split k pos)) := by
  let path : List (Fin 61) := [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  obtain ⟨⟨⟨pc,live,⟨am,regs⟩⟩,state,size,order,width,hd,cap⟩,pp,blk,before⟩ := start
  have hi := block.2.1
  have max := e.valid.upper
  have hs := headSlot e.valid (show k ≤ q.top by omega)
  have ub := upperBlock block (Nat.le_trans lo le)
  obtain ⟨sa,sb,sc,off⟩ := blockSlots e.valid ub
  have diff := widthsNe (show j < k+1 by omega) (by omega)
  have shr := shrink (show k+1 ≤ 41 by omega)
  have prev : ptr s+word (head (k+1))-8#64 = ptr s+word (head k) := by
    rw [←nextHead]
    bv_omega
  have dec := decOrder k
  have w1 := Before.store e.valid before hs (Nat.ne_of_lt (headBelow e.valid (by omega : k ≤ q.top))) (word (pos+2^k))
  have w2 := Before.store e.valid w1 sa (by omega) (freeTag k)
  have w3 := Before.store e.valid w2 sb (by omega) (-1#64)
  have w4 := Before.store e.valid w3 sc (by omega) (-1#64)
  have im0 := loaded e before.1
  have im1 := loaded e w1.1
  have im2 := loaded e w2.1
  have im3 := loaded e w3.1
  have im4 := loaded e w4.1
  have gw0 := (before.1.2.2.1 _ _).trans (e.slotRights _ hs).2
  have gw1 := (w1.1.2.2.1 _ _).trans (e.slotRights _ sa).2
  have gw2 := (w2.1.2.2.1 _ _).trans (e.slotRights _ sb).2
  have gw3 := (w3.1.2.2.1 _ _).trans (e.slotRights _ sc).2
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient,BitVec.ofNat_add,BitVec.add_assoc,freeTag,HeapFree.freeTag,HeapFree.flag] at pc live am state size order width hd cap pp blk diff shr prev dec im0 im1 im2 im3 im4 gw0 gw1 gw2 gw3
  have all : Located b t path ∧ trace b t path = record b s q (.split k pos) ∧
      (Loop s (roll b t path) q (b+148) k (word (2^j)) ∧ (roll b t path).readReg64 .x7 = word pos ∧ (roll b t path).readReg64 .x8 = ptr s+word (q.start+pos)) ∧ (roll b t path).mem = Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (t.mem) (ptr s+word (head k)) (word (pos+2^k))) (ptr s+word (q.start+(pos+2^k))) (freeTag k)) (ptr s+word (q.start+(pos+2^k)+8)) (-1#64)) (ptr s+word (q.start+(pos+2^k)+16)) (-1#64) := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,freeTag,HeapFree.freeTag,HeapFree.flag,BitVec.ofNat_add,pc,live,am,state,size,order,width,hd,cap,pp,blk,diff,shr,prev,dec,im0,im1,im2,im3,im4,gw0,gw1,gw2,gw3] <;> (intro i hi; have g := regs i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run,⟨held.1,held.2.1,held.2.2,by rw [mem]; exact w4⟩,?_⟩
  rw [mem]
  rfl

end Libp2p.HeapAlloc.ARM64
