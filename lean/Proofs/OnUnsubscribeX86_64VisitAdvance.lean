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

theorem visitAdvance (e : Boundary rights c s) (h : Skipping c s t i j) (fit : j < c.a.q.peers) :
    ∃ u, Segment rights c.base t (nextEvents c) u ∧ Visiting c s u i (j+1) := by
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have aindex := h.index
  have aremaining := h.remaining
  have loaded0 := loaded e h.frame
  have val40 := h.rack.stride
  rw [← readView] at val40
  have grantval40 := (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have cellInc := cellNext c.a i j
  have indexInc := indexStep j
  have peerDec := peerNext c.a.q fit
  have jump80 := e.target 247 (by decide)
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive acell aindex aremaining loaded0 val40 grantval40 cellInc indexInc peerDec jump80
  let path : List (Fin 97) := [77, 78, 79, 80]
  have run : Located c.base t path ∧ trace t path = (nextEvents c) ∧ (∀ o ∈ (nextEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,val40,grantval40,cellInc,indexInc,peerDec,jump80]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,val40,grantval40,cellInc,indexInc,peerDec,jump80]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨?_,by rw [mem];exact h.frame,?_,by rw [mem];exact h.saved⟩,?_,?_⟩,by rw [mem];exact h.rack,?_,?_,?_⟩,by rw [mem];exact h.prior⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,val40,grantval40,cellInc,indexInc,peerDec,jump80]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,val40,grantval40,cellInc,indexInc,peerDec,jump80] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,val40,grantval40,cellInc,indexInc,peerDec,jump80]

end Libp2p.OnUnsubscribe.X86_64
