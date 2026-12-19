import Proofs.FanoutMaintainX86_64Scan

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure DrawAt (c : Call) (s t : Cpu) : Prop extends Held c s t where
  pc : t.rip = c.shuffle
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.base+317
  list : t.regs.rdi = c.a.list
  range : t.regs.rsi = c.rangePtr
  drbg : t.regs.rdx = c.a.drbg
  first : (view t.mem).read64 c.rangePtr = 0
  size : (view t.mem).read64 (c.rangePtr+8) = word (pool c.a.q).length

theorem setup (e : Boundary rights c s) (h : At c s t (c.base+275)) (d : Collected c.a (view t.mem)) :
    ∃ u, Segment rights c.base t (setupEvents c) u ∧ DrawAt c s u ∧ Collected c.a (view u.mem) := by
  have saved0 := h.saved
  have d0 := d
  have f0 := h.frame
  have w1 : c.localWord (c.frame+64) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let n1 := poke t.mem (c.frame+64) (0)
  have saved1 : Slots c s (view n1) := by
    unfold n1
    rw [writeView]
    exact saved0.temp e w1 (temp64 c) _
  have d1 : Collected c.a (view n1) :=
    (localUntouched e t.mem w1 _).collected e.geometry d0
  have f1 : Same c s n1 := Same.writeAt e f0 (.inl w1) _
  have w2 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let n2 := poke n1 (c.frame+72) (word (pool c.a.q).length)
  have saved2 : Slots c s (view n2) := by
    unfold n2
    rw [writeView]
    exact saved1.temp e w2 (temp72 c) _
  have d2 : Collected c.a (view n2) :=
    (localUntouched e n1 w2 _).collected e.geometry d1
  have f2 : Same c s n2 := Same.writeAt e f1 (.inl w2) _
  have w3 : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))
  let n3 := poke n2 (c.frame-8) (c.base+317)
  have saved3 : Slots c s (view n3) := by
    unfold n3
    rw [writeView]
    exact saved2.temp e w3 (tempret c) _
  have d3 : Collected c.a (view n3) :=
    (localUntouched e n2 w3 _).collected e.geometry d2
  have f3 : Same c s n3 := Same.writeAt e f2 (.inl w3) _
  have lo : (view n3).read64 (c.frame+64) = 0 := by
    simp only [writeView,n1,n2,n3]
    rw [(keepStore _ _ (e.isolated _ w3 _ w1 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    rw [(keepStore _ _ (e.isolated _ w2 _ w1 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have hi : (view n3).read64 (c.frame+72) = word (pool c.a.q).length := by
    simp only [writeView,n1,n2,n3]
    rw [(keepStore _ _ (e.isolated _ w3 _ w2 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have pc := h.ipAt
  have live := h.live
  have stack := h.stack
  have code := loaded e f0
  have transfer : peek t.mem (c.frame+16) = c.a.transfer := by rw [readView]; exact saved0.transfer
  have list : peek t.mem (c.frame+24) = c.a.list := by rw [readView]; exact saved0.list
  have size : peek t.mem c.a.transfer = word (pool c.a.q).length := by rw [readView]; exact d.count
  have drbg : peek n2 (c.frame+40) = c.a.drbg := by rw [readView]; exact saved2.drbg
  have rd16 := (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have rd24 := (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have rd40 := (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have rdN := (e.reads (c.a.transfer) (.inr (.inl (.inl rfl))))
  have wr1 := (e.writes (c.frame+64) (.inl w1))
  have code1 := loaded e f1
  have wr2 := (e.writes (c.frame+72) (.inl w2))
  have code2 := loaded e f2
  have wr3 := (e.writes (c.frame-8) (.inl w3))
  have target := e.shufflePC
  have link : peek n3 (c.frame-8) = c.base+317 := localRead _ _ _
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,setupEvents,n1,n2,n3] at pc code live stack transfer list size drbg rd16 rd24 rd40 rdN wr1 code1 wr2 code2 wr3 target link
  let path : List (Fin 100) := [64, 65, 66, 67, 68, 69, 70, 71]
  have run : Located c.base t path ∧ trace t path = setupEvents c ∧ (∀ o ∈ setupEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      setupEvents,n1,n2,n3,
      pc,code,live,stack,transfer,list,size,drbg,rd16,rd24,rd40,rdN,wr1,code1,wr2,code2,wr3,target,link]
  let u := roll t path
  have mem : u.mem = n3 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      setupEvents,n1,n2,n3,
      pc,code,live,stack,transfer,list,size,drbg,rd16,rd24,rd40,rdN,wr1,code1,wr2,code2,wr3,target,link]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem]; exact f3,?_,by rw [mem]; exact saved3⟩,
    ?_,?_,?_,?_,?_,?_,by rw [mem]; exact lo,by rw [mem]; simpa [Call.rangePtr,BitVec.add_assoc] using hi⟩,by rw [mem]; exact d3⟩
  · exact h.live
  · exact h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      setupEvents,n1,n2,n3,
      pc,code,live,stack,transfer,list,size,drbg,rd16,rd24,rd40,rdN,wr1,code1,wr2,code2,wr3,target,link]

end Libp2p.FanoutMaintain.X86_64
