import Proofs.PeerDownARM64Gossip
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
set_option maxHeartbeats 6000000

theorem move (h : Held c s t) (live : u.status = .Running)
    (mem : Stable c.owned s.mem u.mem)
    (state : ScoreMeshLeave.ARM64.retained u = ScoreMeshLeave.ARM64.retained t)
    (regs : ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 →
      u.readReg64 (.gpr i) = t.readReg64 (.gpr i))
    (vec : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → u.readVReg128 i = t.readVReg128 i) :
    Held c s u :=
  ⟨live,mem,state.trans h.state,
    fun j hj a b => (regs j hj a b).trans (h.regs j hj a b),
    fun j a b => (vec j a b).trans (h.vectors j a b)⟩


theorem prepareAction (e : Boundary c s) (h : At c s t (c.base+28))
    (slots : Slots c s t.mem) :
    ∃ u, Segment c.base t (prepareActionEvents c) u ∧ Held c s u ∧ u.pc = c.base-88544 ∧ u.sp = c.frame ∧
      u.mem = (poke (poke t.mem (c.frame+48) (80)) (c.frame+56) (8)) ∧ u.fpsr = t.fpsr ∧ ptr u = c.a.actions ∧ arg u = c.work ∧ u.readReg64 .lr = c.base+52 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g9_0 := (h.stable.2.2.1 (c.frame+48) 8).trans (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have d9_0 := storeStable (x:=c.frame+48) e h.stable (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (80)
  have g9_1 := (h.stable.2.2.1 (c.frame+56) 8).trans (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have d9_1 := storeStable (x:=c.frame+56) e d9_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (8)
  have img9 := loaded e d9_1
  have g10_0 := d9_1.2.1 (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have acts : peek (poke (poke t.mem (c.frame+48) (80)) (c.frame+56) (8)) (c.frame+32) = c.a.actions := by
    rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img acts g9_0 g9_1 img9 g10_0 aligned
  let path : List (Fin 61) := [7, 8, 9, 10, 11, 12]
  have run : Located c.base t path ∧ trace c.base t path = prepareActionEvents c := by
    simp [path,trace,Located,roll,prepareActionEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,g9_0,g9_1,img9,g10_0,aligned]
  let u := roll c.base t path
  have memory : u.mem = (poke (poke t.mem (c.frame+48) (80)) (c.frame+56) (8)) := by
    simp [u,path,trace,Located,roll,prepareActionEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,g9_0,g9_1,img9,g10_0,aligned]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d9_1
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,prepareActionEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,g9_0,g9_1,img9,g10_0,aligned]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,held,?_,?_,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,prepareActionEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,acts,g9_0,g9_1,img9,g10_0,aligned]

end Libp2p.PeerDown.ARM64
