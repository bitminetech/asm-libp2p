import Proofs.PeerDownX86_64Choose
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
set_option maxHeartbeats 900000


theorem releaseJob (e : Boundary rights c s) (h : At c s t (c.base+289))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.regs.rdx = c.a.peer)
    (old : Original c.a (peek t.mem)) :
    ∃ u, Segment rights c.base t (releaseJobEvents c) u ∧ Held c s u ∧ u.rip = c.base-61152 ∧ u.regs.rsp = (c.frame-8) ∧
      u.mem = (poke (poke t.mem (c.frame) (word c.a.q.release.count)) (c.frame-8) (c.base+316)) ∧ u.mxcsr = t.mxcsr ∧ ptr u = c.work ∧ arg u = c.a.child.cell ∧ u.regs.rdx = c.a.peer := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g59_0 := (e.reads (c.a.request+16) (.inr (.inr (.inl (.inl (.inr (.inr (.inl rfl))))))))
  have g61_0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have d61_0 := storeStable (x:=c.frame) e h.stable (.inl (.inl rfl)) (word c.a.q.release.count)
  have img61 := loaded e d61_0
  have g62_0 := (e.reads (c.a.request+24) (.inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl rfl)))))))))
  have g65_0 := (e.writes (c.frame-8) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))
  have d65_0 := storeStable (x:=c.frame-8) e d61_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (c.base+316)
  have canonicalAt := e.releasePC
  have rows := old.count
  have n := rowCount c.a
  have commute := BitVec.add_comm (word c.a.q.departure.cellOffset) c.a.state
  have off : peek (poke t.mem c.frame (word c.a.q.release.count)) (c.a.request+24) =
      word c.a.q.departure.cellOffset := by
    have sep : c.a.request+24 ≠ c.frame := by
      intro eq
      apply (e.stackApart _ (e.slot c.frame (.inl rfl) c.frame ⟨0,by decide,by simp [GossipPeerDown.word]⟩)).2.1
      exact ⟨24,by decide,eq.symm⟩
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.a.request+24) e (.inl (.inl rfl))
        (.inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg sep]
    exact old.cell
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img state req peer rows n off commute g59_0 g61_0 img61 g62_0 g65_0 canonicalAt
  let path : List (Fin 69) := [59, 60, 61, 62, 63, 64, 65]
  have run : Located c.base t path ∧ trace t path = releaseJobEvents c ∧ (∀ o ∈ releaseJobEvents c, permits rights o) := by
    simp [path,trace,Located,roll,releaseJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,rows,n,off,commute,g59_0,g61_0,img61,g62_0,g65_0,canonicalAt,GossipPeerDown.Args.cell,Args.child]
  let u := roll t path
  have memory : u.mem = (poke (poke t.mem (c.frame) (word c.a.q.release.count)) (c.frame-8) (c.base+316)) := by
    simp [u,path,trace,Located,roll,releaseJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,rows,n,off,commute,g59_0,g61_0,img61,g62_0,g65_0,canonicalAt,GossipPeerDown.Args.cell,Args.child]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d65_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,releaseJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,rows,n,off,commute,g59_0,g61_0,img61,g62_0,g65_0,canonicalAt,GossipPeerDown.Args.cell,Args.child]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),held,?_,?_,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,releaseJobEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,rows,n,off,commute,g59_0,g61_0,img61,g62_0,g65_0,canonicalAt,GossipPeerDown.Args.cell,Args.child]
theorem releaseJobFrame (e : Boundary rights c s) (slots : Slots c s t.mem)
    (mem : u.mem = (poke (poke t.mem (c.frame) (word c.a.q.release.count)) (c.frame-8) (c.base+316))) :
    Stable c.stackBytes t.mem u.mem ∧ Slots c s u.mem ∧
    peek u.mem (c.frame) = word c.a.q.release.count ∧
    peek u.mem (c.frame-8) = c.base+316 := by
  have d0 := unchanged t.mem c.stackBytes
  have d1 := d0.word (p:=c.frame) (v:=word c.a.q.release.count) (fun b hb =>
    e.slot _ (.inl rfl) b hb)
  have d2 := d1.word (p:=c.frame-8) (v:=c.base+316) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) b hb)
  refine ⟨mem.symm ▸ d2,⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ,?_ ⟩
  all_goals rw [mem]
  · rw [loadStore (m:=(poke t.mem (c.frame) (word c.a.q.release.count))) (x:=c.frame-8) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+48) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (m:=(poke t.mem (c.frame) (word c.a.q.release.count))) (x:=c.frame-8) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+56) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (m:=(poke t.mem (c.frame) (word c.a.q.release.count))) (x:=c.frame-8) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+64) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (m:=(poke t.mem (c.frame) (word c.a.q.release.count))) (x:=c.frame-8) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+72) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (m:=(poke t.mem (c.frame) (word c.a.q.release.count))) (x:=c.frame-8) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.stack) e (.inl (.inl rfl)) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=(poke t.mem (c.frame) (word c.a.q.release.count))) (x:=c.frame-8) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame) e (.inl (.inl rfl)) (.inl (.inl rfl)),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke t.mem (c.frame) (word c.a.q.release.count))) (x:=c.frame-8) (y:=c.frame-8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))),writeView,if_pos rfl]

end Libp2p.PeerDown.X86_64
