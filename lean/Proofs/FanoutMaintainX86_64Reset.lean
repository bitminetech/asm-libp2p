import Proofs.FanoutMaintainX86_64Full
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

structure Filtered (c : Call) (s t : Cpu) : Prop extends At c s t (c.base+120) (goal c.a.q) where
  data : Pending c.a (view t.mem)

structure ClearAt (c : Call) (s t : Cpu) (j : Nat) : Prop extends At c s t (c.base+166) (goal c.a.q) where
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list
  stride : t.regs.r8 = (word (c.a.q.stride))
  stop : t.regs.r9 = (word ((retained c.a.q).length))
  index : t.regs.rax = (word (c.a.q.count-j))
  cursor : t.regs.r10 = (c.a.flags j)
  data : Rebuild c.a (clearedAt c.a.q j) (view t.mem)

theorem reset (e : Boundary rights c s) (h : Filtered c s t) :
    ∃ u, Segment rights c.base t (resetEvents c) u ∧ ClearAt c s u 0 := by
  have w : c.a.edit (c.a.topic+296) := .inr (.inl rfl)
  have data := Pending.reset e.geometry h.data
  let m := poke t.mem (c.a.topic+296) (word (retained c.a.q).length)
  have frame : Same c s m := Same.writeAt e h.frame (.inr w) _
  have saved : Slots c s (view m) (goal c.a.q) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have peers : peek t.mem (c.frame) = c.a.peers := by
    rw [readView]
    exact h.saved.peers
  have rd0 := (e.reads (c.frame) (.inl (.inl rfl)))
  have column : peek t.mem (c.frame+8) = c.a.column := by
    rw [readView]
    exact h.saved.column
  have rd8 := (e.reads (c.frame+8) (.inl (.inr (.inl rfl))))
  have transfer : peek t.mem (c.frame+16) = c.a.transfer := by
    rw [readView]
    exact h.saved.transfer
  have rd16 := (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have list : peek t.mem (c.frame+24) = c.a.list := by
    rw [readView]
    exact h.saved.list
  have rd24 := (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have topic : peek t.mem (c.frame+32) = c.a.topic := by
    rw [readView]
    exact h.saved.topic
  have rd32 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have count : peek m (c.frame+48) = word c.a.q.count := by
    rw [readView]
    exact saved.count
  have rd48 := (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have survivorsCount : peek t.mem c.a.transfer = word (retained c.a.q).length := by
    rw [readView]
    exact h.data.count
  have stride : peek m (c.a.transfer+8) = word c.a.q.stride := by
    rw [readView]
    unfold m
    rw [writeView]
    exact data.stride
  have wr := (e.writes (c.a.topic+296) (.inr w))
  have rd := (e.reads (c.a.transfer) (.inr (.inl (.inl rfl))))
  have st := (e.reads (c.a.transfer+8) (.inr (.inl (.inr (.inl rfl)))))
  have after := loaded e frame
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m] at aipAt astack alive loaded0 peers rd0 column rd8 transfer rd16 list rd24 topic rd32 count rd48 survivorsCount stride wr rd st after
  let path : List (Fin 100) := [25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
  have run : Located c.base t path ∧ trace t path = resetEvents c ∧ (∀ o ∈ resetEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,peers,rd0,column,rd8,transfer,rd16,list,rd24,topic,rd32,count,rd48,survivorsCount,stride,wr,rd,st,after]
  let u := roll t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,peers,rd0,column,rd8,transfer,rd16,list,rd24,topic,rd32,count,rd48,survivorsCount,stride,wr,rd,st,after]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,by rw [mem];unfold m;rw [writeView];exact data⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,peers,rd0,column,rd8,transfer,rd16,list,rd24,topic,rd32,count,rd48,survivorsCount,stride,wr,rd,st,after]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,peers,rd0,column,rd8,transfer,rd16,list,rd24,topic,rd32,count,rd48,survivorsCount,stride,wr,rd,st,after] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,peers,rd0,column,rd8,transfer,rd16,list,rd24,topic,rd32,count,rd48,survivorsCount,stride,wr,rd,st,after]

end Libp2p.FanoutMaintain.X86_64
