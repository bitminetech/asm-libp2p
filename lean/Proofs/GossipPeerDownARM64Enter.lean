import Proofs.GossipPeerDownARM64Begin
namespace Libp2p.GossipPeerDown.ARM64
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

theorem stackStore (e : Boundary c s) (h : Stable c.stackBytes s.mem m)
    (w : c.localWord x) (v : Word) : Stable c.stackBytes s.mem (poke m x v) :=
  h.word (p:=x) (v:=v) (fun b hb => e.slot _ w b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)

theorem keepInput (e : Boundary c s) (h : Stable c.stackBytes s.mem m)
    (k : c.a.input x) : peek m x = peek s.mem x := by
  apply MeshRemove.ARM64.kept (x:=x) h
  rintro b ⟨j,hj⟩ hs
  exact (e.stackApart b hs).2 (e.geometry.withinInput x k b ⟨j.val,j.isLt,hj⟩)

theorem local0 (e : Boundary c s) : Stable c.stackBytes s.mem (spill0 c s) :=
  stackStore (x:=c.frame) e (unchanged s.mem c.stackBytes) (.inl rfl) (s.readReg64 .x29)
theorem local1 (e : Boundary c s) : Stable c.stackBytes s.mem (spill1 c s) :=
  stackStore (x:=c.frame+8) e (local0 e) (.inr (.inl rfl)) (c.caller)
theorem local2 (e : Boundary c s) : Stable c.stackBytes s.mem (spill2 c s) :=
  stackStore (x:=c.frame+24) e (local1 e) (.inr (.inr (.inl rfl))) (c.a.time)
theorem local3 (e : Boundary c s) : Stable c.stackBytes s.mem (spill3 c s) :=
  stackStore (x:=c.frame+32) e (local2 e) (.inr (.inr (.inr (.inl rfl)))) (c.a.scoring)
theorem local4 (e : Boundary c s) : Stable c.stackBytes s.mem (spill4 c s) :=
  stackStore (x:=c.frame+40) e (local3 e) (.inr (.inr (.inr (.inr (.inl rfl))))) (word c.a.q.rows.length)
theorem local5 (e : Boundary c s) : Stable c.stackBytes s.mem (spill5 c s) :=
  stackStore (x:=c.frame+48) e (local4 e) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.a.cell)
theorem local6 (e : Boundary c s) : Stable c.stackBytes s.mem (spill6 c s) :=
  stackStore (x:=c.frame+56) e (local5 e) (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) (c.a.topic)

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
  have w0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have w1 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have i1 := loaded e (safe1 e)
  have w2 := ((safe1 e).2.2.1 (c.frame+24) 8).trans (e.writes (c.frame+24) (.inl (.inr (.inr (.inl rfl)))))
  have i2 := loaded e (safe2 e)
  have w3 := ((safe2 e).2.2.1 (c.frame+32) 8).trans (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have w4 := ((safe2 e).2.2.1 (c.frame+40) 8).trans (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have i4 := loaded e (safe4 e)
  have w5 := ((safe4 e).2.2.1 (c.frame+48) 8).trans (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have w6 := ((safe4 e).2.2.1 (c.frame+56) 8).trans (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))
  have i6 := loaded e (safe6 e)
  have v0 := (keepInput (x:=c.a.request+16) e (local1 e) (.inr (.inr (.inl rfl)))).trans e.inputs.count
  have r0 := (safe1 e).2.1 (c.a.request+16) 8 (e.reads (c.a.request+16) (.inr (.inr (.inr (.inr (.inl rfl))))))
  have v1 := (keepInput (x:=c.a.request+24) e (local1 e) (.inr (.inr (.inr (.inl rfl))))).trans e.inputs.cell
  have r1 := (safe1 e).2.1 (c.a.request+24) 8 (e.reads (c.a.request+24) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have v2 := (keepInput (x:=c.a.request+32) e (local1 e) (.inr (.inr (.inr (.inr rfl))))).trans e.inputs.topic
  have r2 := (safe1 e).2.1 (c.a.request+32) 8 (e.reads (c.a.request+32) (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  simp [word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,spill6,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.lr,Reg.x29,State.spAligned] at hsp pc live state req code link align aligned w0 w1 i1 w2 i2 w3 w4 i4 w5 w6 i6 v0 r0 v1 r1 v2 r2
  let path : List (Fin 53) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  have run : Located c.base s path ∧ trace c.base s path = lead c := by
    simp [path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,spill6,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.lr,Reg.x29,State.spAligned,hsp,pc,live,state,req,code,link,align,aligned,w0,w1,i1,w2,i2,w3,w4,i4,w5,w6,i6,v0,r0,v1,r1,v2,r2]
  let t := roll c.base s path
  have mem : t.mem = spill6 c s := by
    simp [t,path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,spill6,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.lr,Reg.x29,State.spAligned,hsp,pc,live,state,req,code,link,align,aligned,w0,w1,i1,w2,i2,w3,w4,i4,w5,w6,i6,v0,r0,v1,r1,v2,r2]
  have stable : Stable c.owned s.mem t.mem := mem.symm ▸ safe6 e
  refine ⟨t,run.2 ▸ run.1.run,?_⟩
  constructor
  · constructor
    all_goals first | exact stable | simp [t,path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,spill6,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.lr,Reg.x29,State.spAligned,hsp,pc,live,state,req,code,link,align,aligned,w0,w1,i1,w2,i2,w3,w4,i4,w5,w6,i6,v0,r0,v1,r1,v2,r2]
    intro j hj h29 h30
    have excl : ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 3#5 ∧ i ≠ 4#5 ∧ i ≠ 5#5 ∧ i ≠ 6#5 ∧ i ≠ 7#5 := by decide
    obtain ⟨a,b,d,f,g⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg h29,if_neg h30]
  all_goals first | exact mem | simp [t,path,trace,Located,roll,lead,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,spill6,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.lr,Reg.x29,State.spAligned,hsp,pc,live,state,req,code,link,align,aligned,w0,w1,i1,w2,i2,w3,w4,i4,w5,w6,i6,v0,r0,v1,r1,v2,r2]

end Libp2p.GossipPeerDown.ARM64
