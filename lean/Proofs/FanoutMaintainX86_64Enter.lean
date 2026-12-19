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

structure Entered (c : Call) (s t : Cpu) : Prop extends At c s t (if expired c.a.q then c.base+70 else c.base+115) c.a.q.degree where
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list
  topic : t.regs.r8 = c.a.topic
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read32 (view t.mem).read8

theorem enter (e : Boundary rights c s) :
    ∃ t, Segment rights c.base s (leadEvents c) t ∧ Entered c s t := by
  have hstart := e.start
  have hlive := e.live
  have hpeers := e.peers
  have hcolumn := e.column
  have htransfer := e.transfer
  have hlist := e.list
  have htopic := e.topic
  have hdrbg := e.drbg
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  have halignment := e.alignment
  have haligned := e.aligned
  have w0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have i0 := loaded e (safe0 e)
  have w1 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have i1 := loaded e (safe1 e)
  have w2 := (e.writes (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have i2 := loaded e (safe2 e)
  have w3 := (e.writes (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have i3 := loaded e (safe3 e)
  have w4 := (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have i4 := loaded e (safe4 e)
  have w5 := (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have i5 := loaded e (safe5 e)
  have w6 := (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have i6 := loaded e (safe6 e)
  have w7 := (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have i7 := loaded e (safe7 e)
  have r0 := (e.reads (c.a.transfer) (.inr (.inl (.inl rfl))))
  have v0 : peek (spill5 c s) (c.a.transfer) = word c.a.q.count := by
    rw [readView]
    have keep := (intact5 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (Unchanged.whole (fun _ y => keep _ (y.within (by decide)))).trans e.inputs.header.1.1
  have r48 := (e.reads (c.a.transfer+48) (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have v48 : peek (spill6 c s) (c.a.transfer+48) = word c.a.q.degree := by
    rw [readView]
    have keep := (intact6 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (keep.part (i := 48) (by decide)).whole.trans e.inputs.header.2.1
  have r40 := (e.reads (c.a.transfer+40) (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have v40 : peek (spill7 c s) (c.a.transfer+40) = c.a.q.now := by
    rw [readView]
    have keep := (intact7 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (keep.part (i := 40) (by decide)).whole.trans e.inputs.header.1.2.2.2.2.2
  have r56 := (e.reads (c.a.transfer+56) (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))
  have v56 : peek (spill7 c s) (c.a.transfer+56) = c.a.q.ttl := by
    rw [readView]
    have keep := (intact7 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (keep.part (i := 56) (by decide)).whole.trans e.inputs.header.2.2
  have readLast := (e.reads (c.a.topic+304) (.inr (.inr (.inr (.inl rfl)))))
  have prev : peek (spill7 c s) (c.a.topic+304) = c.a.q.last := by
    rw [readView]
    exact ((intact7 e).inputs e.geometry e.inputs).topic.2.2.2.1
  have slots : Slots c s (view (spill7 c s)) c.a.q.degree := by
    simp only [spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,writeView]
    exact savedWords e _
  have target := e.target 115 (by decide)
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7] at hstart hlive hpeers hcolumn htransfer hlist htopic hdrbg hsp hlink hcode halignment haligned w0 i0 w1 i1 w2 i2 w3 i3 w4 i4 w5 i5 w6 i6 w7 i7 r0 v0 r48 v48 r40 v40 r56 v56 readLast prev target
  let path : List (Fin 100) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  have run : Located c.base s path ∧ trace s path = leadEvents c ∧ (∀ o ∈ leadEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,carry,Value.uval,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,w6,i6,w7,i7,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev,target]
  let t := roll s path
  have mem : t.mem = spill7 c s := by
    simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,carry,Value.uval,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,w6,i6,w7,i7,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev,target] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]
  refine ⟨t,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact safe7 e,?_,by rw [mem];exact slots⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,by rw [mem];exact (intact7 e).inputs e.geometry e.inputs⟩⟩
  · simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,carry,Value.uval,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,w6,i6,w7,i7,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev,target] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]
  · simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,carry,Value.uval,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,w6,i6,w7,i7,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev,target] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]
  · have br : expired c.a.q ↔ ¬ (c.a.q.now-c.a.q.last).toNat ≤ c.a.q.ttl.toNat :=
      Nat.not_le.symm
    simp [t,br,ite_not,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,carry,Value.uval,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,w6,i6,w7,i7,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev,target] <;> split <;> rename_i test <;> simp [test]
  all_goals simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,carry,Value.uval,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,w0,i0,w1,i1,w2,i2,w3,i3,w4,i4,w5,i5,w6,i6,w7,i7,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev,target] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]

end Libp2p.FanoutMaintain.X86_64
