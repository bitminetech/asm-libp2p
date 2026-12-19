import Proofs.FanoutMaintainExpired
import Proofs.FanoutMaintainX86_64Active
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem expire (e : Boundary rights c s) (h : Entered c s t) (old : expired c.a.q) :
    ∃ u, Segment rights c.base t (expireEvents c ++ if release c.a.q then releaseEvents c else []) u ∧ Filtered c s u := by
  have pc := h.ipAt
  rw [if_pos old] at pc
  have w : c.a.edit c.a.transfer := .inr (.inr (.inl rfl))
  have top : c.a.edit c.a.topic := .inl rfl
  have loc : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have degree : goal c.a.q = 0 := if_pos old
  let m1 := poke t.mem c.a.transfer 0
  let m := poke m1 (c.frame+56) 0
  have f1 : Same c s m1 := Same.writeAt e h.frame (.inr w) _
  have frame : Same c s m := Same.writeAt e f1 (.inl loc) _
  have saved : Slots c s (view m) (goal c.a.q) := by
    unfold m m1
    rw [writeView,writeView,degree]
    exact ((h.saved.edit e w 0).adjust e 0)
  have state : Stale c.a (view m) := by
    unfold m m1
    rw [writeView,writeView]
    exact stale e.geometry h.fresh old fun y hy => e.stackApart y (e.slot _ loc _ hy)
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have atransfer := h.transfer
  have atopic := h.topic
  have loaded0 := loaded e h.frame
  have flags : peek m (c.a.topic+8) = c.a.q.flags := by
    rw [readView]
    exact state.flags
  have rd8 := (e.reads (c.a.topic+8) (.inr (.inr (.inr (.inr (.inl rfl))))))
  have peers : peek m (c.a.topic+312) = c.a.q.peers := by
    rw [readView]
    exact state.peers
  have rd312 := (e.reads (c.a.topic+312) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have mesh : peek m (c.a.topic+288) = c.a.q.mesh := by
    rw [readView]
    exact state.mesh
  have rd288 := (e.reads (c.a.topic+288) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have wr0 := (e.writes (c.a.transfer) (.inr w))
  have wr1 := (e.writes (c.frame+56) (.inl loc))
  have wr2 := (e.writes (c.a.topic) (.inr top))
  have target := e.target 120 (by decide)
  have loaded1 := loaded e f1
  have loaded2 := loaded e frame
  by_cases free : release c.a.q
  · rw [if_pos free]
    have data := state.data
    rw [if_pos free] at data
    unfold release at free
    let n := poke m c.a.topic 0
    have finalFrame : Same c s n := Same.writeAt e frame (.inr top) _
    have finalSlots : Slots c s (view n) (goal c.a.q) := by
      unfold n
      rw [writeView]
      exact saved.edit e top _
    have finalData : Pending c.a (view n) := by
      unfold n
      rw [writeView]
      exact data
    have loaded3 := loaded e finalFrame
    simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m,m1,n] at aipAt astack alive atransfer atopic loaded0 flags rd8 peers rd312 mesh rd288 wr0 wr1 wr2 target loaded1 loaded2 loaded3
    let path : List (Fin 100) := [16, 17, 18, 19, 20, 21, 22, 23]
    have run : Located c.base t path ∧ trace t path = (expireEvents c ++ releaseEvents c) ∧ (∀ o ∈ (expireEvents c ++ releaseEvents c), permits rights o) := by
      simp [path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2,loaded3]
    let u := roll t path
    have mem : u.mem = n := by simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2,loaded3]
    refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact finalFrame,?_,by rw [mem]; exact finalSlots⟩,?_,?_⟩,
      by rw [mem]; exact finalData⟩⟩
    · simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2,loaded3]
    · simpa [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2,loaded3] using h.keep
    all_goals simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2,loaded3]
  · rw [if_neg free,List.append_nil]
    have data := state.data
    rw [if_neg free] at data
    change c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh ≠ 0#64 at free
    simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m,m1] at aipAt astack alive atransfer atopic loaded0 flags rd8 peers rd312 mesh rd288 wr0 wr1 wr2 target loaded1 loaded2
    let path : List (Fin 100) := [16, 17, 18, 19, 20, 21]
    have run : Located c.base t path ∧ trace t path = expireEvents c ∧ (∀ o ∈ expireEvents c, permits rights o) := by
      simp [path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2]
    let u := roll t path
    have mem : u.mem = m := by simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2]
    refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
      by rw [mem]; exact data⟩⟩
    · simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2]
    · simpa [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2] using h.keep
    all_goals simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,
        aipAt,astack,alive,atransfer,atopic,loaded0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,target,loaded1,loaded2]

end Libp2p.FanoutMaintain.X86_64
