import Proofs.OnUnsubscribeX86_64Search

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

structure Selected (c : Call) (s t : Cpu) (i : Nat) : Prop extends
    Looking c s t (c.base+132) where
  cell : t.regs.rdi = word i
  topic : t.regs.rsi = c.a.topic i
  flags : t.regs.rax = (c.a.q.topic i).flags

theorem choose (e : Boundary rights c s) (h : LocatedRow c s t (some i))
    (found : OnUnsubscribe.target c.a.q = some i) (test : subscribed (c.a.q.topic i)) :
    ∃ u, Segment rights c.base t (selectEvents c i) u ∧ Selected c s u i := by
  have hi := targetBound found
  obtain ⟨cell,topic⟩ := h.placed i rfl
  have pc : t.rip = c.base+116 := h.ipAt
  have bit : (c.a.q.topic i).flags &&& 1#64 ≠ 0#64 := test
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have grant0 := (e.reads (c.a.topic i+8) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩))))))
  have flags := h.fresh.flags i hi
  rw [← readView] at flags
  have jump := e.target 434 (by decide)
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive loaded0 cell topic bit grant0 flags jump
  let path : List (Fin 97) := [30, 31, 32]
  have run : Located c.base t path ∧ trace t path = (selectEvents c i) ∧ (∀ o ∈ (selectEvents c i), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨?_,(by rw [mem]; exact h.frame),?_,(by rw [mem]; exact h.saved)⟩,?_,?_⟩,(by rw [mem]; exact h.fresh),(by rw [mem]; exact h.untouched)⟩,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]

theorem inactive (e : Boundary rights c s) (h : LocatedRow c s t (some i))
    (found : OnUnsubscribe.target c.a.q = some i) (test : ¬subscribed (c.a.q.topic i)) :
    ∃ u, Segment rights c.base t (selectEvents c i) u ∧ Looking c s u (c.base+434) := by
  have hi := targetBound found
  obtain ⟨cell,topic⟩ := h.placed i rfl
  have pc : t.rip = c.base+116 := h.ipAt
  have bit : (c.a.q.topic i).flags &&& 1#64 = 0#64 := by simpa [subscribed] using test
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have grant0 := (e.reads (c.a.topic i+8) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩))))))
  have flags := h.fresh.flags i hi
  rw [← readView] at flags
  have jump := e.target 434 (by decide)
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive loaded0 cell topic bit grant0 flags jump
  let path : List (Fin 97) := [30, 31, 32]
  have run : Located c.base t path ∧ trace t path = (selectEvents c i) ∧ (∀ o ∈ (selectEvents c i), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,(by rw [mem]; exact h.frame),?_,(by rw [mem]; exact h.saved)⟩,?_,?_⟩,(by rw [mem]; exact h.fresh),(by rw [mem]; exact h.untouched)⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,bit,grant0,flags,jump]


end Libp2p.OnUnsubscribe.X86_64
