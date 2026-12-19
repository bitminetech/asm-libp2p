import Proofs.FanoutMaintainX86_64Select

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure MarkAt (c : Call) (s t : Cpu) (j : Nat) : Prop extends At c s t (c.base+382) where
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list
  stride : t.regs.r8 = (word (c.a.q.stride))
  stop : t.regs.r9 = (word (limit c.a.q))
  index : t.regs.rax = (word (j))
  data : Marked c.a j (view t.mem).read64 (view t.mem).read32

theorem resume (e : Boundary rights c s) (h : Selected c s t) :
    ∃ u, Segment rights c.base t (resumeEvents c) u ∧ MarkAt c s u 0 := by
  have w : c.a.edit (c.a.topic+296) := .inr (.inl rfl)
  have ok : c.writable (c.a.topic+296) := .inr w
  have mark := h.drawn.mark e.geometry
  have stride := (keepStore (view t.mem) (sizeAfter c.a.q)
    (e.geometry.transferTopic.flip.left (i := 296) (k := 8) (by decide))).part (i := 8) (k := 8) (by decide)
  have stride := stride.whole.trans h.drawn.stride
  have prev : peek t.mem (c.a.topic+296) = word (retained c.a.q).length := by
    rw [readView]
    exact h.drawn.size
  have getPrev := (e.reads (c.a.topic+296) (.inr (.inr (.inl rfl))))
  let m := poke t.mem (c.a.topic+296) (sizeAfter c.a.q)
  have frame : Same c s m := Same.writeAt e h.frame ok _
  have saved : Slots c s (view m) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have marked : Marked c.a 0 (view m).read64 (view m).read32 := by
    unfold m
    rw [writeView]
    exact mark
  have step : peek m (c.a.transfer+8) = word c.a.q.stride := by
    rw [readView]
    unfold m; rw [writeView]; exact stride
  have writeOk := (e.writes (c.a.topic+296) ok)
  have readOk := (e.reads (c.a.transfer+8) (.inr (.inl (.inr (.inl rfl)))))
  have before := loaded e h.frame
  have after := loaded e frame
  have alive := h.live
  have aipAt := h.ipAt
  have atopic := h.topic
  have alimit := h.limit
  have atransfer := h.transfer
  have alist := h.list
  have apeers := h.peers
  have acolumn := h.column
  have astack := h.stack
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m,sizeAfter] at prev getPrev before after step writeOk readOk alive aipAt atopic alimit atransfer alist apeers acolumn astack
  let path : List (Fin 100) := [82, 83, 84, 85, 86]
  have run : Located c.base t path ∧ trace t path = resumeEvents c ∧ (∀ o ∈ resumeEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resumeEvents,m,sizeAfter,prev,getPrev,zero,Value.writeView,Regs.get,Value.trunc,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack]
  let u := roll t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resumeEvents,m,sizeAfter,prev,getPrev,zero,Value.writeView,Regs.get,Value.trunc,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact frame,?_,by rw [mem];exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact marked⟩⟩
  · exact h.live
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resumeEvents,m,sizeAfter,prev,getPrev,zero,Value.writeView,Regs.get,Value.trunc,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resumeEvents,m,sizeAfter,prev,getPrev,zero,Value.writeView,Regs.get,Value.trunc,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack]

theorem startMark (e : Boundary rights c s) (h : DrawAt c s t) (d : Collected c.a (view t.mem))
    (empty : (retained c.a.q).length < goal c.a.q) :
    ∃ u v, DrawRun c t u ∧ Segment rights c.base u (drawEvents c) v ∧ MarkAt c s v 0 := by
  obtain ⟨u,run,atU,data,len⟩ := invokeDraw e h d empty
  obtain ⟨w,first,sel⟩ := selectLimit e atU data len
  obtain ⟨v,last,mark⟩ := resume e sel
  exact ⟨u,v,run,first.append last,mark⟩

end Libp2p.FanoutMaintain.X86_64
