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

theorem runToolarge (e : CallBoundary b s q)
    (start : Sizing b s t q (q.top+1)) :
    ∃ u, Segment b t (record b s q (.tooLarge)) u ∧ Done s u q ∧
      u.mem = applyEdits Memory.write64 (ptr s) (out s) t.mem (edits q (.tooLarge)) := by
  let path : List (Fin 61) := [5, 6, 58, 59, 60]
  obtain ⟨⟨⟨pc,live,⟨am,regs⟩⟩,state,size,order,width,hd,cap⟩,dst,mem0⟩ := start
  have wh := output s q 0
  have gw := e.writeOut
  have gt := pastCapacity e.valid
  have cmp0 := Nat.le_of_lt gt
  have cmp1 : word (2^(q.top+1)) ≠ word q.capacity := widthsNe (Nat.lt_succ_self _) (Nat.succ_le_succ e.valid.upper)
  have im2 := loaded e wh
  have lr := regs 30#5 (by decide)
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc live am state size order width hd cap dst mem0 gw cmp0 cmp1 im2 lr
  have all : Located b t path ∧ trace b t path = record b s q (.tooLarge) ∧
      (Preserved s (roll b t path) ∧ ptr (roll b t path) = 0) ∧ (roll b t path).mem = Memory.write64 s.mem (out s) 0 := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,pc,live,am,state,size,order,width,hd,cap,dst,mem0,gw,cmp0,cmp1,im2,lr] <;> (intro i hi; have g := regs i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run,⟨held.1,held.2,by rw [mem]; exact wh⟩,?_⟩
  rw [mem,mem0]
  rfl

end Libp2p.HeapAlloc.ARM64
