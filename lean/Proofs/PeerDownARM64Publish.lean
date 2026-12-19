import Proofs.PeerDownARM64Source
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
set_option maxHeartbeats 1800000


theorem publish (e : Boundary c s) (h : At c s t (c.base+56))
    (slots : Slots c s t.mem) (old : Original c.a (peek t.mem))
    (room : ShellEvent.Fits c.a.q.action) (count : peek t.mem (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action)) :
    ∃ u, Segment c.base t (publishEvents c) u ∧ At c s u (c.base+100) ∧
      u.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) ∧ u.fpsr = t.fpsr ∧ arg u = c.a.peer ∧ u.readReg64 .x5 = word c.a.q.id.length ∧ u.readReg64 .x2 = c.a.record := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g14_0 := h.stable.2.1 (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have g14_1 := h.stable.2.1 (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have g15_0 := h.stable.2.1 (c.a.actions+16) 8 (e.reads (c.a.actions+16) (.inr (.inl (.inr (.inr (.inr (.inr (.inl (.inr (.inr rfl))))))))))
  have g18_0 := h.stable.2.1 (c.frame+24) 8 (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have g19_0 := h.stable.2.1 (c.a.request) 8 (e.reads (c.a.request) (.inr (.inr (.inl (.inl rfl)))))
  have g20_0 := h.stable.2.1 (c.a.peer) 8 (e.reads (c.a.peer) (.inr (.inl (.inl (.inl (.inl rfl))))))
  have g23_0 := h.stable.2.1 (c.a.peer+16) 8 (e.reads (c.a.peer+16) (.inr (.inl (.inr (.inl rfl)))))
  have g24_0 := (h.stable.2.2.1 (c.a.record+16) 8).trans (e.writes (c.a.record+16) (.inr (.inr ⟨room,.inl rfl⟩)))
  have d24_0 := storeStable (x:=c.a.record+16) e h.stable (.inr (.inr ⟨room,.inl rfl⟩)) (handle c.a.q)
  have g24_1 := (h.stable.2.2.1 (c.a.record+24) 8).trans (e.writes (c.a.record+24) (.inr (.inr ⟨room,.inr rfl⟩)))
  have d24_1 := storeStable (x:=c.a.record+24) e d24_0 (.inr (.inr ⟨room,.inr rfl⟩)) (word c.a.q.id.length)
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have acts := slots.actions
  have peer := slots.peer
  have req := slots.request
  have index := old.index
  have gen := old.generation
  have cursor := recordCursor c.a room
  have packed := oldHandle e.geometry
  have size := old.length
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img acts peer req index gen cursor packed size count g14_0 g14_1 g15_0 g18_0 g19_0 g20_0 g23_0 g24_0 g24_1 aligned
  let path : List (Fin 61) := [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
  have run : Located c.base t path ∧ trace c.base t path = publishEvents c := by
    simp [path,trace,Located,roll,publishEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g14_0,g14_1,g15_0,g18_0,g19_0,g20_0,g23_0,g24_0,g24_1,aligned]
  let u := roll c.base t path
  have memory : u.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) := by
    simp [u,path,trace,Located,roll,publishEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g14_0,g14_1,g15_0,g18_0,g19_0,g20_0,g23_0,g24_0,g24_1,aligned]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d24_1
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,publishEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g14_0,g14_1,g15_0,g18_0,g19_0,g20_0,g23_0,g24_0,g24_1,aligned]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,publishEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g14_0,g14_1,g15_0,g18_0,g19_0,g20_0,g23_0,g24_0,g24_1,aligned]

end Libp2p.PeerDown.ARM64
