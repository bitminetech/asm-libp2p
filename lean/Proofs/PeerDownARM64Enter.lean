import Proofs.PeerDownARM64Begin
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

theorem start (e : Boundary c s) :
    ∃ t, Segment c.base s (lead c) t ∧ Entered c s t := by
  have hsp := e.sp
  have pc := e.start
  have live := e.live
  have state := e.state
  have req := e.request
  have code := e.code
  have link := e.link
  have align := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have aligned := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  have acts := e.actions
  have offset : peek (spill3 c s) (c.a.request+40) = word c.a.q.peerOffset := by
    refine Eq.trans ?_ e.inputs.offset
    apply MeshRemove.ARM64.kept (x:=c.a.request+40) (local3 e)
    rintro b ⟨j,hj⟩ hs
    apply (e.stackApart b hs).2.1
    refine ⟨40+j.val,by omega,?_⟩
    rw [hj,BitVec.add_assoc,GossipPeerDown.word,BitVec.ofNat_add]
    rfl
  have reqRead := (safe3 e).2.1 (c.a.request+40) 8 (e.reads (c.a.request+40) (.inr (.inr (.inr rfl))))
  have w0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have w1 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have i1 := loaded e (safe1 e)
  have w2 := ((safe1 e).2.2.1 (c.frame+16) 8).trans (e.writes (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have w3 := ((safe1 e).2.2.1 (c.frame+24) 8).trans (e.writes (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have i3 := loaded e (safe3 e)
  have w4 := ((safe3 e).2.2.1 (c.frame+32) 8).trans (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have w5 := ((safe3 e).2.2.1 (c.frame+40) 8).trans (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have i5 := loaded e (safe5 e)
  simp [word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.lr,Reg.x29] at hsp pc live state req code link acts align aligned offset reqRead w0 w1 i1 w2 w3 i3 w4 w5 i5
  let path : List (Fin 61) := [0, 1, 2, 3, 4, 5, 6]
  have run : Located c.base s path ∧ trace c.base s path = lead c := by
    simp [path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.lr,Reg.x29,hsp,pc,live,state,req,code,link,acts,align,aligned,offset,reqRead,w0,w1,i1,w2,w3,i3,w4,w5,i5]
  let t := roll c.base s path
  have mem : t.mem = spill5 c s := by
    simp [t,path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.lr,Reg.x29,hsp,pc,live,state,req,code,link,acts,align,aligned,offset,reqRead,w0,w1,i1,w2,w3,i3,w4,w5,i5]
  have stable : Stable c.owned s.mem t.mem := mem.symm ▸ safe5 e
  refine ⟨t,run.2 ▸ run.1.run,?_⟩
  constructor
  · constructor
    all_goals first | exact stable | simp [t,path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.lr,Reg.x29,hsp,pc,live,state,req,code,link,acts,align,aligned,offset,reqRead,w0,w1,i1,w2,w3,i3,w4,w5,i5]
    intro j hj h29 h30
    have excl : ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 3#5 ∧ i ≠ 4#5 ∧ i ≠ 5#5 ∧ i ≠ 6#5 ∧ i ≠ 7#5 := by decide
    obtain ⟨a,b,d,f,g⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg h29,if_neg h30]
  all_goals first | exact mem | simp [t,path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.lr,Reg.x29,hsp,pc,live,state,req,code,link,acts,align,aligned,offset,reqRead,w0,w1,i1,w2,w3,i3,w4,w5,i5]

end Libp2p.PeerDown.ARM64
