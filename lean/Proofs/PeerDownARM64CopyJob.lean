import Proofs.PeerDownARM64Publish
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000


theorem copyJob (e : Boundary c s) (h : At c s t (c.base+100))
    (peer : arg t = c.a.peer) (size : t.readReg64 .x5 = word c.a.q.id.length)
    (record : t.readReg64 .x2 = c.a.record) :
    ∃ u, Segment c.base t (copyJobEvents c) u ∧ Held c s u ∧ u.pc = c.base-90320 ∧ u.sp = c.frame ∧
      u.mem = (poke (poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0)) (c.frame+88) (word c.a.q.id.length)) ∧ u.fpsr = t.fpsr ∧ ptr u = c.work ∧ arg u = c.a.source ∧ u.readReg64 .x2 = c.a.target ∧ u.readReg64 .lr = c.base+132 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g26_0 := (h.stable.2.2.1 (c.frame+48) 8).trans (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have d26_0 := storeStable (x:=c.frame+48) e h.stable (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (0)
  have g26_1 := (h.stable.2.2.1 (c.frame+56) 8).trans (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have d26_1 := storeStable (x:=c.frame+56) e d26_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (48)
  have img26 := loaded e d26_1
  have g27_0 := (d26_1.2.2.1 (c.frame+64) 8).trans (e.writes (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have d27_0 := storeStable (x:=c.frame+64) e d26_1 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (48)
  have g27_1 := (d26_1.2.2.1 (c.frame+72) 8).trans (e.writes (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have d27_1 := storeStable (x:=c.frame+72) e d27_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (0)
  have img27 := loaded e d27_1
  have g28_0 := (d27_1.2.2.1 (c.frame+80) 8).trans (e.writes (c.frame+80) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))
  have d28_0 := storeStable (x:=c.frame+80) e d27_1 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (0)
  have g28_1 := (d27_1.2.2.1 (c.frame+88) 8).trans (e.writes (c.frame+88) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))
  have d28_1 := storeStable (x:=c.frame+88) e d28_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (word c.a.q.id.length)
  have img28 := loaded e d28_1
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img peer size record g26_0 g26_1 img26 g27_0 g27_1 img27 g28_0 g28_1 img28 aligned
  let path : List (Fin 61) := [25, 26, 27, 28, 29, 30, 31, 32]
  have run : Located c.base t path ∧ trace c.base t path = copyJobEvents c := by
    simp [path,trace,Located,roll,copyJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,size,record,g26_0,g26_1,img26,g27_0,g27_1,img27,g28_0,g28_1,img28,aligned,Args.source,Args.target]
  let u := roll c.base t path
  have memory : u.mem = (poke (poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0)) (c.frame+88) (word c.a.q.id.length)) := by
    simp [u,path,trace,Located,roll,copyJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,size,record,g26_0,g26_1,img26,g27_0,g27_1,img27,g28_0,g28_1,img28,aligned,Args.source,Args.target]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d28_1
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,copyJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,size,record,g26_0,g26_1,img26,g27_0,g27_1,img27,g28_0,g28_1,img28,aligned,Args.source,Args.target]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,held,?_,?_,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,copyJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,size,record,g26_0,g26_1,img26,g27_0,g27_1,img27,g28_0,g28_1,img28,aligned,Args.source,Args.target]

end Libp2p.PeerDown.ARM64
