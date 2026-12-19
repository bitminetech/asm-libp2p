import Proofs.GossipPeerDownX86_64Begin
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

theorem stackStore (e : Boundary rights c s) (h : Stable c.stackBytes s.mem m)
    (w : c.localWord x) (v : Word) : Stable c.stackBytes s.mem (poke m x v) :=
  h.word (p:=x) (v:=v) (fun b hb => e.slot _ w b hb)

theorem keepInput (e : Boundary rights c s) (h : Stable c.stackBytes s.mem m)
    (k : c.a.input x) : peek m x = peek s.mem x := by
  apply MeshRemove.X86_64.kept (x:=x) h
  rintro b ⟨j,hj⟩ hs
  exact (e.stackApart b hs).2 (e.geometry.withinInput x k b ⟨j.val,j.isLt,hj⟩)

theorem local0 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill0 c s) :=
  stackStore (x:=c.frame+8) e (unchanged s.mem c.stackBytes) (.inl rfl) (c.a.time)
theorem local1 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill1 c s) :=
  stackStore (x:=c.frame+16) e (local0 e) (.inr (.inl rfl)) (c.a.scoring)
theorem local2 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill2 c s) :=
  stackStore (x:=c.frame+24) e (local1 e) (.inr (.inr (.inl rfl))) (word c.a.q.rows.length)
theorem local3 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill3 c s) :=
  stackStore (x:=c.frame+32) e (local2 e) (.inr (.inr (.inr (.inl rfl)))) (c.a.cell)
theorem local4 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill4 c s) :=
  stackStore (x:=c.frame+40) e (local3 e) (.inr (.inr (.inr (.inr (.inl rfl))))) (c.a.topic)
theorem local5 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill5 c s) :=
  stackStore (x:=c.frame-8) e (local4 e) (.inr (.inr (.inr (.inr (.inr rfl))))) (c.base+63)

theorem start (e : Boundary rights c s) :
    ∃ t, Segment rights c.base s (lead c) t ∧ Entered c s t := by
  have hsp := e.sp
  have pc := e.start
  have live := e.live
  have state := e.state
  have req := e.request
  have code := e.code
  have link := e.link
  have target := e.dropPC
  have w0 := (e.writes (c.frame+8) (.inl (.inl rfl)))
  have i0 := loaded e (safe0 e)
  have w1 := (e.writes (c.frame+16) (.inl (.inr (.inl rfl))))
  have i1 := loaded e (safe1 e)
  have w2 := (e.writes (c.frame+24) (.inl (.inr (.inr (.inl rfl)))))
  have i2 := loaded e (safe2 e)
  have w3 := (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have i3 := loaded e (safe3 e)
  have w4 := (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have i4 := loaded e (safe4 e)
  have w5 := (e.writes (c.frame-8) (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))))
  have i5 := loaded e (safe5 e)
  have v0 := (keepInput (x:=c.a.request+16) e (local1 e) (.inr (.inr (.inl rfl)))).trans e.inputs.count
  have r0 := (e.reads (c.a.request+16) (.inr (.inr (.inl (.inr (.inr (.inl rfl)))))))
  have v1 := (keepInput (x:=c.a.request+24) e (local2 e) (.inr (.inr (.inr (.inl rfl))))).trans e.inputs.cell
  have r1 := (e.reads (c.a.request+24) (.inr (.inr (.inl (.inr (.inr (.inr (.inl rfl))))))))
  have v2 := (keepInput (x:=c.a.request+32) e (local3 e) (.inr (.inr (.inr (.inr rfl))))).trans e.inputs.topic
  have r2 := (e.reads (c.a.request+32) (.inr (.inr (.inl (.inr (.inr (.inr (.inr rfl))))))))
  simp [word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,read,write,ret,BitVec.add_comm (word c.a.q.cellOffset) c.a.state,BitVec.add_comm (word c.a.q.topicOffset) c.a.state] at hsp pc live state req code link target w0 i0 w1 i1 w2 i2 w3 i3 w4 i4 w5 i5 v0 r0 v1 r1 v2 r2
  let path : List (Fin 61) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  have run : Located c.base s path ∧ trace s path = lead c ∧ (∀ o ∈ lead c, permits rights o) := by
    simp [path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,read,write,ret,BitVec.add_comm (word c.a.q.cellOffset) c.a.state,BitVec.add_comm (word c.a.q.topicOffset) c.a.state,hsp,pc,live,state,req,code,link,target,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,v0,r0,v1,r1,v2,r2]
  let t := roll s path
  have mem : t.mem = spill5 c s := by
    simp [t,path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,read,write,ret,BitVec.add_comm (word c.a.q.cellOffset) c.a.state,BitVec.add_comm (word c.a.q.topicOffset) c.a.state,hsp,pc,live,state,req,code,link,target,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,v0,r0,v1,r1,v2,r2]
  have stable : Stable c.owned s.mem t.mem := mem.symm ▸ safe5 e
  refine ⟨t,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_⟩
  constructor
  · constructor
    all_goals first | exact stable | simp [t,path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,read,write,ret,BitVec.add_comm (word c.a.q.cellOffset) c.a.state,BitVec.add_comm (word c.a.q.topicOffset) c.a.state,hsp,pc,live,state,req,code,link,target,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,v0,r0,v1,r1,v2,r2]

  all_goals first | exact mem | simp [t,path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Args.time,Args.scoring,Args.cell,Args.topic,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,spill5,read,write,ret,BitVec.add_comm (word c.a.q.cellOffset) c.a.state,BitVec.add_comm (word c.a.q.topicOffset) c.a.state,hsp,pc,live,state,req,code,link,target,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,v0,r0,v1,r1,v2,r2]

end Libp2p.GossipPeerDown.X86_64
