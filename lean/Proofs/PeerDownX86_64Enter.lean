import Proofs.PeerDownX86_64Begin
namespace Libp2p.PeerDown.X86_64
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

theorem start (e : Boundary rights c s) :
    ∃ t, Segment rights c.base s (lead c) t ∧ Entered c s t := by
  have hsp := e.sp
  have pc := e.start
  have live := e.live
  have state := e.state
  have req := e.request
  have code := e.code
  have link := e.link
  have target := e.gossipPC
  have acts := e.actions
  have offset : peek (spill2 c s) (c.a.request+40) = word c.a.q.peerOffset := by
    refine Eq.trans ?_ e.inputs.offset
    apply MeshRemove.X86_64.kept (x:=c.a.request+40) (local2 e)
    rintro b ⟨j,hj⟩ hs
    apply (e.stackApart b hs).2.1
    refine ⟨40+j.val,by omega,?_⟩
    rw [hj,BitVec.add_assoc,GossipPeerDown.word,BitVec.ofNat_add]
    rfl
  have reqRead := (e.reads (c.a.request+40) (.inr (.inr (.inl (.inr rfl)))))
  have w0 := (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have i0 := loaded e (safe0 e)
  have w1 := (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have i1 := loaded e (safe1 e)
  have w2 := (e.writes (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have i2 := loaded e (safe2 e)
  have w3 := (e.writes (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have i3 := loaded e (safe3 e)
  have w4 := (e.writes (c.frame-8) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))
  have i4 := loaded e (safe4 e)
  simp [word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,read,write,ret] at hsp pc live state req code link acts target offset reqRead w0 i0 w1 i1 w2 i2 w3 i3 w4 i4
  have commute := BitVec.add_comm (BitVec.ofNat 64 c.a.q.peerOffset) c.a.state
  let path : List (Fin 69) := [0, 1, 2, 3, 4, 5, 6, 7]
  have run : Located c.base s path ∧ trace s path = lead c ∧ (∀ o ∈ lead c, permits rights o) := by
    simp [path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,commute,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,read,write,ret,hsp,pc,live,state,req,code,link,acts,target,offset,reqRead,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4]
  let t := roll s path
  have mem : t.mem = spill4 c s := by
    simp [t,path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,commute,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,read,write,ret,hsp,pc,live,state,req,code,link,acts,target,offset,reqRead,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4]
  have stable : Stable c.owned s.mem t.mem := mem.symm ▸ safe4 e
  refine ⟨t,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_⟩
  constructor
  · constructor
    all_goals first | exact stable | simp [t,path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,commute,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,read,write,ret,hsp,pc,live,state,req,code,link,acts,target,offset,reqRead,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4]

  all_goals first | exact mem | simp [t,path,trace,Located,roll,lead,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,commute,
      word,Call.frame,Args.peer,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,spill0,spill1,spill2,spill3,spill4,read,write,ret,hsp,pc,live,state,req,code,link,acts,target,offset,reqRead,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4]

end Libp2p.PeerDown.X86_64
