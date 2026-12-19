import Proofs.OnUnsubscribeX86_64Position

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem visitSkip (e : Boundary rights c s) (h : Visiting c s t i j) (env : Environment rights c s)
    (yes : active c.a.q i) (fit : j < c.a.q.peers) (test : ¬joined (c.a.q.row j)) :
    ∃ u, Segment rights c.base t (moreEvents c ++ memberEvents c i j) u ∧ Skipping c s u i j := by
  have more := peerMore e.geometry fit
  have bits : (c.a.q.row j).leave.departure.member &&& 2#64 = 0#64 := by simpa [joined,ScoreMeshLeave.joined] using test
  have val := env.member i yes j fit (view t.mem) h.prior
  have prior : beforeRow c s i (j+1) (project c.a (view t.mem)) := by
    rw [nextRow,if_neg test];exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have aindex := h.index
  have aremaining := h.remaining
  have loaded0 := loaded e h.frame
  rw [← readView] at val
  have canRead := (e.reads (c.a.cell i j) (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,yes,j,fit,rfl⟩)))))))
  have jump58 := e.target 353 (by decide)
  have jump61 := e.target 338 (by decide)
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive acell aindex aremaining loaded0 more bits val canRead jump58 jump61
  let path : List (Fin 97) := [57, 58, 59, 60, 61]
  have run : Located c.base t path ∧ trace t path = (moreEvents c ++ memberEvents c i j) ∧ (∀ o ∈ (moreEvents c ++ memberEvents c i j), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      moreEvents,memberEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,more,bits,val,canRead,jump58,jump61]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      moreEvents,memberEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,more,bits,val,canRead,jump58,jump61]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨?_,by rw [mem];exact h.frame,?_,by rw [mem];exact h.saved⟩,?_,?_⟩,by rw [mem];exact h.rack,?_,?_,?_⟩,by rw [mem];exact prior⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      moreEvents,memberEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,more,bits,val,canRead,jump58,jump61]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      moreEvents,memberEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,more,bits,val,canRead,jump58,jump61] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      moreEvents,memberEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,more,bits,val,canRead,jump58,jump61]

end Libp2p.OnUnsubscribe.X86_64
