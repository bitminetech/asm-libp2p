import Proofs.CtlPruneX86_64Search
import Proofs.CtlPruneRemoval
import Proofs.MeshRemoveX86_64Equal

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

structure Selected (c : Call) (s t : Cpu) (pos i : Nat) : Prop extends
    At c s t (if joined (c.a.q.row i) then c.base+391 else c.base+409)
      pos (fields c.a.q) (c.a.cell i) where
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8
  cell : t.regs.rdi = c.a.cell i
  topic : t.regs.rsi = c.a.topic i

structure Waiting (c : Call) (s t : Cpu) (pos i : Nat) : Prop extends
    At c s t (c.base+409) pos (fields c.a.q) (c.a.cell i) where
  data : Staged .x86_64 c.a (view t.mem)

structure Removing (c : Call) (s t : Cpu) (pos i : Nat) : Prop extends
    Held c s t pos (fields c.a.q) (c.a.cell i) where
  pc : t.rip = c.remove
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.base+409
  cell : t.regs.rdi = c.a.cell i
  topic : t.regs.rsi = c.a.topic i
  clock : t.regs.rdx = c.a.request+32
  scoring : t.regs.rcx = c.a.request+40
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8

theorem bypass (h : Selected c s t pos i) (found : CtlPrune.target c.a.q = some i)
    (skip : ¬joined (c.a.q.row i)) : Waiting c s t pos i := by
  have here := h.toAt
  rw [if_neg skip] at here
  exact ⟨here,noRemoval h.fresh found skip⟩

theorem selectRow (e : Boundary rights c s) (h : LocatedRow c s t pos (some i))
    (found : CtlPrune.target c.a.q = some i) :
    ∃ u, Segment rights c.base t (selectEvents c i) u ∧ Selected c s u pos i := by
  have hi := targetBound _ found
  obtain ⟨cell,topic⟩ := h.placed i rfl
  have pc : t.rip = c.base+377 := h.ipAt
  have item1 : c.localWord (c.frame+32) := (.inr (.inr (.inl rfl)))
  let a1 := (view t.mem).write64 (c.frame+32) (c.a.cell i)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view t.mem) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  let w1 := poke t.mem (c.frame+32) (c.a.cell i)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have write1 := (e.writes (c.frame+32) (.inl item1))
  have code1 := loaded e ok1
  have readcell := (e.reads (c.a.cell i) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩))))))))
  have bits := (still1.records i hi).fields.member
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView]
  rw [← eq1,← readView] at bits
  have jump := e.target 409 (by decide)
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,w1,a1] at aipAt astack alive loaded0 cell topic write1 code1 readcell bits jump
  let path : List (Fin 103) := [84, 85, 86, 87]
  have run : Located c.base t path ∧ trace t path = selectEvents c i ∧ (∀ o ∈ selectEvents c i, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,write1,code1,readcell,bits,jump]
  let u := roll t path
  have mem : u.mem = w1 := by by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simp [u,linked,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,write1,code1,readcell,bits,jump]
  have eq : (view u.mem) = a1 := by
    rw [mem]
    simp only [w1,a1,writeView]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact ok1,?_,by rw [eq]; exact h.saved.selectWords e i⟩,
    ?_,?_⟩,by rw [eq];exact still1,?_,?_⟩⟩
  · by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simp [u,linked,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,write1,code1,readcell,bits,jump]
  · by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simpa [u,linked,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,write1,code1,readcell,bits,jump] using h.keep
  all_goals by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simp [u,linked,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,cell,topic,write1,code1,readcell,bits,jump]

end Libp2p.CtlPrune.X86_64
