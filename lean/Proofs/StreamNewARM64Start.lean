import Proofs.StreamNewARM64Reads
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem start (e : CallBoundary b s q) : Part b s q startPath s (probe b s q) := by
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im1 := localImage e (paired s)
  have im2 := localImage e (savedPair s)
  have im3 := localImage e (savedAll s)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (paired s).2.2.1 (frame s+16) 8
  have g3 := (paired s).2.2.1 (frame s+24) 8
  have g4 := (savedPair s).2.2.1 (frame s+32) 8
  have w2 := (e.stack 16 (by decide)).2
  have w3 := (e.stack 24 (by decide)).2
  have w4 := (e.stack 32 (by decide)).2
  have im4 := localImage e (setupFields s q)
  have im5 := localImage e (setupAll s q)
  have g5 := (savedAll s).2.2.1 (frame s+40) 8
  have g6 := (savedAll s).2.2.1 (frame s+48) 8
  have g7 := (setupFields s q).2.2.1 (frame s+56) 8
  have w5 := (e.stack 40 (by decide)).2
  have w6 := (e.stack 48 (by decide)).2
  have w7 := (e.stack 56 (by decide)).2
  obtain ⟨lo,hi⟩ := ownerRange e.valid
  have countMask := mask e.valid
  have startEq : q.table.offset = q.streams.offset := rfl
  have counted := (readFixed e ((conn q).toNat+1528) (by omega) (savedAll s))
  have rights := (e.stateRights ((conn q).toNat+1528) (fixed e.valid (by omega))).1
  have caEq : ptr s+word ((conn q).toNat+1528) = ptr s+conn q+1528 := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [caEq] at counted rights
  have live := counted.trans e.fields.live
  have owner : (saved s).read64 (arg s) = conn q := by
    refine Eq.trans ((savedAll s).read64 ?_) e.fields.connection
    intro j hj d
    exact (e.separate _ (.inl d)).2.1 ⟨⟨j,by omega⟩,rfl⟩
  have ra := (savedAll s).2.1 _ _ e.flagsR
  have rl := (savedAll s).2.1 _ _ rights
  have r0 := (savedAll s).2.1 _ _ (e.stateRights 1312 (fixed e.valid (by omega))).1
  have r1 := (savedAll s).2.1 _ _ (e.stateRights 1320 (fixed e.valid (by omega))).1
  have f0 := (readFixed e 1312 (by omega) (savedAll s)).trans e.fields.start
  have f1 := (readFixed e 1320 (by omega) (savedAll s)).trans e.fields.count
  simp [startEq,pair,inputs,saved,fields,prepared,frame,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.spAligned,Reg.x29,Reg.lr,State.readReg64,RegFile.read,word] at a d im1 im2 im3 im5 im4 g0 g1 g2 g3 g4 w2 w3 w4 g5 g6 g7 w5 w6 w7 r0 r1 f0 f1 live owner ra rl countMask
  have loc : Located b s startPath := by
    simp [startPath,Located,scalar,r64,address,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,allowed,e.start,e.running,
      e.code,State.spAligned,a,d,im1,im2,im3,g0,g1,g2,g3,g4,w2,w3,w4,im5,im4,g5,g6,g7,w5,w6,w7,r0,r1,f0,f1,ra,rl,live,owner,countMask,startEq]
  have tr : trace b s startPath = startPath.map (event b s q) := by
    simp [owner,live,countMask,startEq,inputs,pair,saved,Reg.x29,Reg.lr,arg,out,HeapFree.ARM64.arg,trace,startPath,event,accesses,instructions,PeerRelease.ARM64.accesses,scalar,
      State.setPC,State.writeReg64,State.readReg64,State.setMem,evalAddrMode,
      RegFile.read,RegFile.write,frame,r64,address,word,e.start,MemWidth.bytes,ptr,HeapFree.ARM64.ptr]
    all_goals try (constructor <;> bv_omega)
  have eq : roll b s startPath = probe b s q := by
    simp [roll,startPath,probe,startEq,countMask,live,owner,fields,prepared,word,f0,f1,pair,inputs,saved,scalar,r64,address,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ptr,arg,
      HeapFree.ARM64.ptr,HeapFree.ARM64.arg,out,frame]
    funext i
    by_cases h4 : i = 4#5 <;> by_cases h5 : i = 5#5 <;> simp [h4,h5]
  unfold Part
  rw [← tr,← eq]
  exact loc.run

structure Live (s t : State) (atPC : Word) : Prop where
  pc : t.pc = atPC
  running : t.status = .Running
  sp : t.sp = frame s
  fp : t.readReg64 .x29 = frame s
  env : ambient t = ambient {s with sp := frame s}
  regs : Kept s t

theorem lookup (e : CallBoundary b s q) :
    ∃ x, AllocSlot.ARM64.Run (b-30784) (probe b s q) x q.table ∧
      Live s x (b+72) ∧ x.mem = checked s q := by
  have h := AllocSlot.ARM64.call_execution e.slotEntry
  have abi := AllocSlot.ARM64.abi_roll (probe b s q) (AllocSlot.ARM64.callSites q.table)
  refine ⟨_,?_,⟨h.2.1,?_,?_,?_,abi.1,?_⟩,h.2.2.2.1⟩
  · rw [AllocSlot.ARM64.Run,← h.2.2.2.2.2]
    exact h.1.observed
  · exact (congrArg State.status abi.1).trans e.running
  · exact congrArg State.sp abi.1
  · exact abi.2 29 (by decide)
  intro i hi ha hb hc
  rw [abi.2 i (by simp; bv_omega)]
  simp [probe,State.readReg64,State.setMem,State.writeReg64,State.setPC,Reg.x29,Reg.lr,
    RegFile.read,RegFile.write,ha,hb,hc]
  repeat
    first | rfl | (split; · bv_omega)

end Libp2p.StreamNew.ARM64
