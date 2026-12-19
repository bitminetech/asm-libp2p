import Proofs.FanoutMaintainX86_64Invoke

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Selected (c : Call) (s t : Cpu) : Prop extends At c s t (c.base+359) where
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list
  topic : t.regs.r8 = c.a.topic
  limit : t.regs.r9 = (word (FanoutMaintain.limit c.a.q))
  drawn : Drawn c.a (view t.mem)

theorem carry (a b : Word) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval]
  apply Bool.eq_iff_iff.mpr
  simp

theorem selectLimit (e : Boundary rights c s) (h : At c s t (c.base+317))
    (data : Drawn c.a (view t.mem)) (len : (view t.mem).read64 (c.rangePtr+8) = word (pool c.a.q).length) :
    ∃ u, Segment rights c.base t (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])) u ∧ Selected c s u := by
  have fits : (word (pool c.a.q).length).toNat = (pool c.a.q).length := by
    have := pool_bound c.a.q
    have := e.geometry.count
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have boundDegree : deficit c.a.q < 2^64 := by
    have := e.geometry.degree
    unfold deficit goal
    split <;> omega
  have degreeFit : (word (deficit c.a.q)).toNat = (deficit c.a.q) := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt boundDegree]
  have pc := h.ipAt
  have stack := h.stack
  have live := h.live
  have code := loaded e h.frame
  have peers : peek t.mem (c.frame) = c.a.peers := by
    rw [readView]
    exact h.saved.peers
  have r0 := (e.reads (c.frame) (.inl (.inl rfl)))
  have column : peek t.mem (c.frame+8) = c.a.column := by
    rw [readView]
    exact h.saved.column
  have r8 := (e.reads (c.frame+8) (.inl (.inr (.inl rfl))))
  have transfer : peek t.mem (c.frame+16) = c.a.transfer := by
    rw [readView]
    exact h.saved.transfer
  have r16 := (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have list : peek t.mem (c.frame+24) = c.a.list := by
    rw [readView]
    exact h.saved.list
  have r24 := (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have topic : peek t.mem (c.frame+32) = c.a.topic := by
    rw [readView]
    exact h.saved.topic
  have r32 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have degree : peek t.mem (c.frame+56) = word (deficit c.a.q) := by
    rw [readView]
    exact h.saved.degree
  have r56 := (e.reads (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have size : peek t.mem (c.frame+72) = word (pool c.a.q).length := by
    rw [readView]
    simpa [Call.rangePtr,BitVec.add_assoc] using len
  have r72 := (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have target := e.target 359 (by decide)
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at pc stack live code peers r0 column r8 transfer r16 list r24 topic r32 degree r56 size r72 target
  have check : ∀ n : Nat, (BitVec.ofNat 64 n).toNat = n % 2^64 := fun n => BitVec.toNat_ofNat n 64
  have f1 := Nat.mod_eq_of_lt boundDegree
  have f2 : (pool c.a.q).length % 2^64 = (pool c.a.q).length := by
    have := pool_bound c.a.q
    have := e.geometry.count
    exact Nat.mod_eq_of_lt (by omega)
  by_cases lt : (pool c.a.q).length < (deficit c.a.q)
  · have ge := Nat.not_le.mpr lt
    let path : List (Fin 100) := [72, 73, 74, 75, 76, 77, 78, 79, 80, 81]
    have run : Located c.base t path ∧ trace t path = (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])) ∧ (∀ o ∈ (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])), permits rights o) := by
      simp [path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]
    let u := roll t path
    have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]
    refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,
      ?_,?_,?_,?_,?_,?_,by rw [mem]; exact data⟩⟩
    · simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]
    · simpa [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target] using h.keep
    all_goals simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_left (Nat.le_of_lt lt),
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]
  · have ge := Nat.le_of_not_lt lt
    let path : List (Fin 100) := [72, 73, 74, 75, 76, 77, 78, 79, 80]
    have run : Located c.base t path ∧ trace t path = (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])) ∧ (∀ o ∈ (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])), permits rights o) := by
      simp [path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]
    let u := roll t path
    have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]
    refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,
      ?_,?_,?_,?_,?_,?_,by rw [mem]; exact data⟩⟩
    · simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]
    · simpa [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target] using h.keep
    all_goals simp [u,path,trace,Located,roll,
        effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
        kept,destination,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
        compareEvents,lowerEvents,limit,lt,ge,check,f1,f2,carry,Value.uval,Nat.min_eq_right ge,
        pc,stack,live,code,peers,r0,column,r8,transfer,r16,list,r24,topic,r32,degree,r56,size,r72,target]

end Libp2p.FanoutMaintain.X86_64
