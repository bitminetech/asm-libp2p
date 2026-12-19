import Models.CtlPruneX86_64Parse
import Proofs.CtlPruneX86_64Begin

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Cursor (c : Call) (s t : Cpu) (pos : Nat) (f : Fields) : Prop extends
    At c s t (c.base+66) pos f where
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8

theorem initialData (e : Boundary rights c s) : Inputs c.a (view s.mem).read64 (view s.mem).read8 := by
  rw [← show read s.mem = (view s.mem).read64 from funext (readView _)]
  exact e.inputs

theorem enter (e : Boundary rights c s) :
    ∃ t, Segment rights c.base s (leadEvents c) t ∧ Cursor c s t 0 (initial c.a.q) := by
  have hstart := e.start
  have hlive := e.live
  have hinput := e.input
  have hrequest := e.request
  have htopics := e.topics
  have hcells := e.cells
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  have wr0 := (e.writes (c.frame+16) (.inl (.inl rfl)))
  have im0 := loaded e (safe0 e)
  have wr1 := (e.writes (c.frame+24) (.inl (.inr (.inl rfl))))
  have im1 := loaded e (safe1 e)
  have wr2 := (e.writes (c.frame+32) (.inl (.inr (.inr (.inl rfl)))))
  have im2 := loaded e (safe2 e)
  have read4 := (e.reads (c.a.request) (.inr (.inl rfl)))
  have val4 := ((intact2 e).header (initialData e).header).1
  rw [← readView] at val4
  have wr3 := (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have im3 := loaded e (safe3 e)
  have read6 := (e.reads (c.a.request+8) (.inr (.inr (.inl rfl))))
  have val6 := ((intact3 e).header (initialData e).header).2.1
  rw [← readView] at val6
  have wr4 := (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have im4 := loaded e (safe4 e)
  have wr5 := (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have im5 := loaded e (safe5 e)
  have wr6 := (e.writes (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have im6 := loaded e (safe6 e)
  have read10 := (e.reads (c.a.request+24) (.inr (.inr (.inr (.inr (.inl rfl))))))
  have val10 := ((intact6 e).header (initialData e).header).2.2.2.1
  rw [← readView] at val10
  have wr7 := (e.writes (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7] at hstart hlive hinput hrequest htopics hcells hsp hlink hcode wr0 im0 wr1 im1 wr2 im2 read4 val4 wr3 im3 read6 val6 wr4 im4 wr5 im5 wr6 im6 read10 val10 wr7
  let path : List (Fin 103) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  have run : Located c.base s path ∧ trace s path = leadEvents c ∧ (∀ o ∈ leadEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,wr0,im0,wr1,im1,wr2,im2,read4,val4,wr3,im3,read6,val6,wr4,im4,wr5,im5,wr6,im6,read10,val10,wr7]
  let t := roll s path
  have mem : t.mem = spill7 c s := by simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,wr0,im0,wr1,im1,wr2,im2,read4,val4,wr3,im3,read6,val6,wr4,im4,wr5,im5,wr6,im6,read10,val10,wr7]
  have slots : Slots c s (view (spill7 c s)) 0 (initial c.a.q) := by
    simp only [leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,writeView]
    exact savedWords e _
  refine ⟨t,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact safe7 e,?_,by rw [mem]; exact slots⟩,?_,?_⟩,
    by rw [mem]; exact (intact7 e).inputs e.geometry (initialData e)⟩⟩
  · simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,wr0,im0,wr1,im1,wr2,im2,read4,val4,wr3,im3,read6,val6,wr4,im4,wr5,im5,wr6,im6,read10,val10,wr7]
  · rfl
  all_goals simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,wr0,im0,wr1,im1,wr2,im2,read4,val4,wr3,im3,read6,val6,wr4,im4,wr5,im5,wr6,im6,read10,val10,wr7]

end Libp2p.CtlPrune.X86_64
