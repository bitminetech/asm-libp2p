import Proofs.PeerDownX86_64Source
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
set_option maxHeartbeats 1800000


theorem publish (e : Boundary rights c s) (h : At c s t (c.base+71))
    (slots : Slots c s t.mem) (old : Original c.a (peek t.mem))
    (room : ShellEvent.Fits c.a.q.action) (count : peek t.mem (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action)) :
    ∃ u, Segment rights c.base t (publishEvents c) u ∧ At c s u (c.base+116) ∧
      u.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) ∧ u.mxcsr = t.mxcsr ∧ arg u = c.a.peer ∧ u.regs.rax = word c.a.q.id.length ∧ u.regs.rdx = c.a.record := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g15_0 := (e.reads (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have g16_0 := (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have g17_0 := (e.reads (c.a.actions+16) (.inr (.inl (.inr (.inr (.inr (.inr (.inl (.inr (.inr rfl))))))))))
  have g19_0 := (e.reads (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have g20_0 := (e.reads (c.a.peer) (.inr (.inl (.inl (.inl (.inl rfl))))))
  have g22_0 := (e.reads (c.a.request) (.inr (.inr (.inl (.inl (.inl rfl))))))
  have g23_0 := (e.writes (c.a.record+16) (.inr (.inr ⟨room,.inl rfl⟩)))
  have d23_0 := storeStable (x:=c.a.record+16) e h.stable (.inr (.inr ⟨room,.inl rfl⟩)) (handle c.a.q)
  have img23 := loaded e d23_0
  have g24_0 := (e.reads (c.a.peer+16) (.inr (.inl (.inr (.inl rfl)))))
  have g25_0 := (e.writes (c.a.record+24) (.inr (.inr ⟨room,.inr rfl⟩)))
  have d25_0 := storeStable (x:=c.a.record+24) e d23_0 (.inr (.inr ⟨room,.inr rfl⟩)) (word c.a.q.id.length)
  have acts := slots.actions
  have peer := slots.peer
  have req := slots.request
  have index := old.index
  have gen := old.generation
  have cursor := recordCursor c.a room
  have packed := oldHandle e.geometry
  have size : peek (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.peer+16) = word c.a.q.id.length := by
    have sep : c.a.peer+16 ≠ c.a.record+16 := by
      intro eq
      have full : covers c.a.peer 184 (c.a.peer+16) := ⟨16,by decide,rfl⟩
      apply e.geometry.separate _ (e.geometry.peerLayout _ full).1
      rw [eq]
      exact e.geometry.actionFields _ ⟨room,.inl rfl⟩ _ ⟨0,by decide,by simp [GossipPeerDown.word]⟩
    rw [loadStore (m:=t.mem) (x:=c.a.record+16) (y:=c.a.peer+16) e
        (.inr (.inr ⟨room,.inl rfl⟩)) (.inr (.inl (.inr (.inl rfl)))),writeView,if_neg sep]
    exact old.length
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img acts peer req index gen cursor packed size count g15_0 g16_0 g17_0 g19_0 g20_0 g22_0 g23_0 img23 g24_0 g25_0
  let path : List (Fin 69) := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
  have run : Located c.base t path ∧ trace t path = publishEvents c ∧ (∀ o ∈ publishEvents c, permits rights o) := by
    simp [path,trace,Located,roll,publishEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g15_0,g16_0,g17_0,g19_0,g20_0,g22_0,g23_0,img23,g24_0,g25_0]
  let u := roll t path
  have memory : u.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) := by
    simp [u,path,trace,Located,roll,publishEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g15_0,g16_0,g17_0,g19_0,g20_0,g22_0,g23_0,img23,g24_0,g25_0]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d25_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,publishEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g15_0,g16_0,g17_0,g19_0,g20_0,g22_0,g23_0,img23,g24_0,g25_0]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,publishEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,peer,req,index,gen,cursor,packed,size,count,g15_0,g16_0,g17_0,g19_0,g20_0,g22_0,g23_0,img23,g24_0,g25_0]

end Libp2p.PeerDown.X86_64
