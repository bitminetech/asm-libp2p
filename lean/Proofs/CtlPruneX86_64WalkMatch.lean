import Proofs.CtlPruneX86_64Tracking

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i j : Nat}

theorem takeMatch (e : Boundary rights c s) (h : Comparing c s t pos i j)
    (hi : i < c.a.q.count)
    (valid : usable c.a.q)
    (len : (c.a.q.row i).name.length = (fields c.a.q).size.toNat)
    (lt : j < (fields c.a.q).size.toNat)
    (eq : inputByte c.a.q j = rowByte c.a.q i j) :
    ∃ u, Segment rights c.base t (matchedEvents c ++ letterEvents c i j ++ sameEvents c) u ∧ Comparing c s u pos i (j+1) := by
  have jb : j < (c.a.q.row i).name.length := by omega
  have inb := byteBound e.geometry valid lt
  have different := sizeNe (by have := (fields c.a.q).size.isLt;omega) (Nat.ne_of_lt lt)
  have bytes := congrArg (BitVec.setWidth 64) eq
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have asize := h.size
  have asrc := h.src
  have acount := h.count
  have atext := h.text
  have aindex := h.index
  have loaded0 := loaded e h.frame
  have left : (view t.mem).read8 (c.a.cursor (fields c.a.q).start + word j) = inputByte c.a.q j := by
    rw [cursorMove]; exact h.fresh.payload _ inb
  have right := h.fresh.names i hi j jb
  change (view t.mem).read8 _ = rowByte c.a.q i j at right
  have leftGrant := e.byteReads _ (.inl ⟨_,inb,(cursorMove c.a _ j)⟩)
  have rightGrant := e.byteReads _ (.inr ⟨i,hi,j,jb,rfl⟩)
  change t.mem.read _ = _ at left right
  have jump73 := e.target 377 (by decide)
  have jump77 := e.target 360 (by decide)
  have jump79 := e.target 334 (by decide)
  have indexUp := indexStep j
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at aipAt astack alive acell atopic asize asrc acount atext aindex loaded0 left right leftGrant rightGrant jump73 jump77 jump79 indexUp jb inb different bytes
  let path : List (Fin 103) := [72, 73, 74, 75, 76, 77, 78, 79]
  have run : Located c.base t path ∧ trace t path = (matchedEvents c ++ letterEvents c i j ++ sameEvents c) ∧ (∀ o ∈ (matchedEvents c ++ letterEvents c i j ++ sameEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      matchedEvents,letterEvents,sameEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,jb,inb,different,bytes,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,left,right,leftGrant,rightGrant,jump73,jump77,jump79,indexUp]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      matchedEvents,letterEvents,sameEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,jb,inb,different,bytes,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,left,right,leftGrant,rightGrant,jump73,jump77,jump79,indexUp]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,by rw [mem]; exact h.fresh⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      matchedEvents,letterEvents,sameEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,jb,inb,different,bytes,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,left,right,leftGrant,rightGrant,jump73,jump77,jump79,indexUp]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      matchedEvents,letterEvents,sameEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,jb,inb,different,bytes,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,left,right,leftGrant,rightGrant,jump73,jump77,jump79,indexUp] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      matchedEvents,letterEvents,sameEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,jb,inb,different,bytes,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,left,right,leftGrant,rightGrant,jump73,jump77,jump79,indexUp]

end Libp2p.CtlPrune.X86_64
