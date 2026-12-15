import Proofs.GSAllocARM64Back
namespace Libp2p.GSAlloc.ARM64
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

theorem runTakeNext (e : CallBoundary b s q) (lo : 6 ≤ j) (le : j ≤ k) (hi : k ≤ q.top) (found : q.first k = some pos)
    {y : Nat} (next : q.next pos = some y) (start : Seeking b s t q j k) :
    ∃ u, Segment b t (record b s q (.take k pos)) u ∧ Selected b s u q j k pos ∧
      u.mem = applyEdits Memory.write64 (ptr s) (out s) t.mem (edits q (.take k pos)) := by
  let path : List (Fin 67) := [16, 17, 18, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]
  obtain ⟨⟨⟨pc,live,⟨am,regs⟩⟩,state,size,order,width,hd,cap⟩,dst,mem0⟩ := start
  have low := Nat.le_trans lo le
  have free := e.valid.free _ low hi _ found
  have sl := headSlot e.valid hi
  have hdr := blockSlots e.valid free.1
  have hd0 := e.fields.first _ low hi
  rw [found] at hd0
  change _ = word pos at hd0
  have nz : word pos ≠ -1#64 := notNil e.valid (header free.1)
  have st := e.fields.start
  have hr := (e.slotRights _ sl).1
  have sr := (e.slotRights _ (offSlot e.valid)).1
  have ow := e.writeOut
  have w1 := afterOut e (word (q.start+pos+16))
  have im1 := loaded e w1.1
  have rd := (outputRead e hdr.2.1 (word (q.start+pos+16))).trans (e.fields.next _ low hi _ found)
  rw [next] at rd
  change _ = word y at rd
  have w2 := Before.store e.valid w1 sl (Nat.ne_of_lt (headBelow e.valid hi)) (word y)
  have im2 := loaded e w2.1
  have nr := w1.1.2.1 _ _ (e.slotRights _ hdr.2.1).1
  have hw := (w1.1.2.2.1 _ _).trans (e.slotRights _ sl).2
  have follow := (free.2.2 _ next).1
  have nz2 : word y ≠ -1#64 := notNil e.valid (header follow)
  have sh := blockSlots e.valid follow
  have w3 := Before.store e.valid w2 sh.2.2.1 (by have := sh.2.2.2; omega) (-1#64)
  have sw := (w2.1.2.2.1 _ _).trans (e.slotRights _ sh.2.2.1).2
  have addr : word pos + (word y - word pos + 16#64) = word y + 16#64 := by bv_omega
  have cmn (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = -1#64) := nilFlag x
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient,BitVec.ofNat_add,BitVec.add_assoc,freeTag,HeapFree.freeTag,HeapFree.flag] at pc live am state size order width hd cap dst mem0 hd0 nz st hr sr ow im1 rd im2 nr hw nz2 sw addr
  have all : Located b t path ∧ trace b t path = record b s q (.take k pos) ∧
      (Loop s (roll b t path) q (b+152) k (word (2^j)) ∧ (roll b t path).readReg64 .x7 = word pos ∧ (roll b t path).readReg64 .x8 = ptr s+word (q.start+pos) ∧ (roll b t path).readReg64 .x2 = out s) ∧ (roll b t path).mem = Memory.write64 (Memory.write64 (Memory.write64 s.mem (out s) (word (q.start+pos+16))) (ptr s+word (head k)) (word y)) (ptr s+word (q.start+y+16)) (-1#64) := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,next,BitVec.ofNat_add,cmn,pc,live,am,state,size,order,width,hd,cap,dst,mem0,hd0,nz,st,hr,sr,ow,im1,rd,im2,nr,hw,nz2,sw,addr] <;> (intro i hi; have g := regs i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run,⟨held.1,held.2.1,held.2.2.1,held.2.2.2,by rw [mem]; exact w3⟩,?_⟩
  rw [mem,mem0,edits,next]
  rfl

end Libp2p.GSAlloc.ARM64
