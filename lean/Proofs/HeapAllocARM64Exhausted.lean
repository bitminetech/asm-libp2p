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

theorem runExhausted (e : CallBoundary b s q) (lo : 6 ≤ j) (le : j ≤ q.top) (empty : q.first q.top = none)
    (start : Seeking b s t q j q.top) :
    ∃ u, Segment b t (record b s q (.exhausted q.top)) u ∧ Done s u q ∧
      u.mem = applyEdits Memory.write64 (ptr s) (out s) t.mem (edits q (.exhausted q.top)) := by
  let path : List (Fin 61) := [15, 16, 17, 18, 19, 58, 59, 60]
  obtain ⟨⟨⟨pc,live,⟨am,regs⟩⟩,state,size,order,width,hd,cap⟩,dst,mem0⟩ := start
  have wh := output s q 0
  have gw := e.writeOut
  have hd0 := e.fields.first _ (Nat.le_trans lo le) (Nat.le_refl q.top)
  rw [empty] at hd0
  change _ = -1#64 at hd0
  have hr := (e.slotRights _ (headSlot e.valid (Nat.le_refl q.top))).1
  have im2 := loaded e wh
  have lr := regs 30#5 (by decide)
  have cmn (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = -1#64) := nilFlag x
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc live am state size order width hd cap dst mem0 gw hd0 hr im2 lr
  have all : Located b t path ∧ trace b t path = record b s q (.exhausted q.top) ∧
      (Preserved s (roll b t path) ∧ ptr (roll b t path) = 0) ∧ (roll b t path).mem = Memory.write64 s.mem (out s) 0 := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,address,
      e.start,e.running,e.code,carryFlag,equalFlag,nilFlag,
      BitVec.add_assoc,Request.capacity,cmn,pc,live,am,state,size,order,width,hd,cap,dst,mem0,gw,hd0,hr,im2,lr] <;> (intro i hi; have g := regs i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run,⟨held.1,held.2,by rw [mem]; exact wh⟩,?_⟩
  rw [mem,mem0]
  rfl

end Libp2p.HeapAlloc.ARM64
