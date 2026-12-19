import Proofs.CtlPruneX86_64Enter

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

structure Ready (c : Call) (s t : Cpu) (pos : Nat) (f : Fields) : Prop extends Held c s t pos f where
  pc : t.rip = c.decoder
  sp : t.regs.rsp = c.frame-8
  link : ret t = c.base+107
  src : t.regs.rdi = c.a.chunk pos
  io : t.regs.rsi = c.io
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8
  offset : (view t.mem).read64 c.io = word (next c.a.q pos).offset
  length : (view t.mem).read64 (c.io+8) = word (c.a.q.input.length-pos)

theorem prepareScan (e : Boundary rights c s) (h : Cursor c s t pos f) :
    ∃ u, Segment rights c.base t (prepareEvents c) u ∧ Ready c s u pos f := by
  have item0 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have item1 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have item2 : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))
  let a0 := (view t.mem).write64 (c.frame+80) (word (next c.a.q pos).offset)
  have kept0 : Slots c s a0 pos f :=
    Slots.temp (x:=c.frame+80) e h.saved item0 (temp80 c) _
  have still0 : Inputs c.a a0.read64 a0.read8 :=
    (show Untouched c.a (view t.mem) a0 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item0 _ hx) hy)).inputs e.geometry h.fresh
  let a1 := a0.write64 (c.frame+88) (word (c.a.q.input.length-pos))
  have kept1 : Slots c s a1 pos f :=
    Slots.temp (x:=c.frame+88) e kept0 item1 (temp88 c) _
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a a0 a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry still0
  let a2 := a1.write64 (c.frame-8) (c.base+107)
  have kept2 : Slots c s a2 pos f :=
    Slots.temp (x:=c.frame-8) e kept1 item2 (tempret c) _
  have still2 : Inputs c.a a2.read64 a2.read8 :=
    (show Untouched c.a a1 a2 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)).inputs e.geometry still1
  have word0 : a2.read64 (c.frame+80) = word (next c.a.q pos).offset := by
    rw [show a2.read64 (c.frame+80) = a1.read64 (c.frame+80) from (keepStore _ _ (e.isolated _ item2 _ item0 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [show a1.read64 (c.frame+80) = a0.read64 (c.frame+80) from (keepStore _ _ (e.isolated _ item1 _ item0 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have word1 : a2.read64 (c.frame+88) = word (c.a.q.input.length-pos) := by
    rw [show a2.read64 (c.frame+88) = a1.read64 (c.frame+88) from (keepStore _ _ (e.isolated _ item2 _ item1 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have word2 : a2.read64 (c.frame-8) = c.base+107 := by
    exact RandomBlock.store_load _ _ _
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have cur := h.saved.cursor
  have sz := h.saved.left
  rw [← readView] at cur sz
  have low := cursorOffset e.geometry pos
  have high := cursorChunk e.geometry pos
  have read40 := (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have read48 := (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have write0 := (e.writes (c.frame+80) (.inl item0))
  let w0 := poke t.mem (c.frame+80) (word (next c.a.q pos).offset)
  have ok0 : Same c s w0 := Same.writeAt e h.frame (.inl item0) _
  have code0 := loaded e ok0
  have write1 := (e.writes (c.frame+88) (.inl item1))
  let w1 := poke w0 (c.frame+88) (word (c.a.q.input.length-pos))
  have ok1 : Same c s w1 := Same.writeAt e ok0 (.inl item1) _
  have code1 := loaded e ok1
  have write2 := (e.writes (c.frame-8) (.inl item2))
  let w2 := poke w1 (c.frame-8) (c.base+107)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have callPC := e.decoderPC
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,prepareEvents,w0,w1,w2] at aipAt astack alive loaded0 cur sz low high read40 read48 write0 code0 write1 code1 write2 callPC
  let path : List (Fin 103) := [12, 13, 14, 15, 16, 17, 18, 19, 20]
  have run : Located c.base t path ∧ trace t path = prepareEvents c ∧ (∀ o ∈ prepareEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      prepareEvents,w0,w1,w2,
      aipAt,astack,alive,loaded0,cur,sz,low,high,read40,read48,write0,code0,write1,code1,write2,callPC]
  let u := roll t path
  have mem : u.mem = w2 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      prepareEvents,w0,w1,w2,
      aipAt,astack,alive,loaded0,cur,sz,low,high,read40,read48,write0,code0,write1,code1,write2,callPC]
  have eq : (view u.mem) = a2 := by
    rw [mem]
    simp only [prepareEvents,w0,w1,w2,a0,a1,a2,writeView]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem]; exact ok2,?_,by rw [eq]; exact kept2⟩,
    ?_,?_,?_,?_,?_,by rw [eq]; exact still2,by rw [eq]; exact word0,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      prepareEvents,w0,w1,w2,
      aipAt,astack,alive,loaded0,cur,sz,low,high,read40,read48,write0,code0,write1,code1,write2,callPC]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      prepareEvents,w0,w1,w2,
      aipAt,astack,alive,loaded0,cur,sz,low,high,read40,read48,write0,code0,write1,code1,write2,callPC] using h.keep
  case refine_5 =>
    rw [ret,mem,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      prepareEvents,w0,w1,w2,
      aipAt,astack,alive,loaded0,cur,sz,low,high,read40,read48,write0,code0,write1,code1,write2,callPC]]
    exact localRead _ _ _
  all_goals first
    | (rw [eq,Call.io,BitVec.add_assoc]; exact word1)
    | simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      prepareEvents,w0,w1,w2,
      aipAt,astack,alive,loaded0,cur,sz,low,high,read40,read48,write0,code0,write1,code1,write2,callPC]

end Libp2p.CtlPrune.X86_64
