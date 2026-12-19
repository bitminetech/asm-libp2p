import Proofs.OnUnsubscribeX86_64Tracking

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem savedWord (e : Boundary rights c s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary rights c s) : Inputs c.a (view s.mem).read64 (view s.mem).read8 := by
  rw [← show read s.mem = (view s.mem).read64 from funext (readView _)]
  exact e.inputs

theorem enter (e : Boundary rights c s) :
    ∃ t, Segment rights c.base s (leadEvents c) t ∧ Starting c s t := by
  have hstart := e.start
  have hlive := e.live
  have hinput := e.input
  have hstate := e.state
  have hnow := e.now
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  let m0 := poke s.mem (c.frame+16) (c.a.state)
  have f0 : Same c s m0 := Same.writeAt e (Same.refl c s) (.inl (.inl rfl)) _
  have u0 : Untouched c.a (view s.mem) (view m0) :=
    (localUntouched e s.mem (.inl rfl) _)
  have wr0 := (e.writes (c.frame+16) (.inl (.inl rfl)))
  have image0 := loaded e f0
  let m1 := poke m0 (c.frame+112) (c.a.now)
  have f1 : Same c s m1 := Same.writeAt e f0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) _
  have u1 : Untouched c.a (view s.mem) (view m1) :=
    u0.trans (localUntouched e m0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) _)
  have wr1 := (e.writes (c.frame+112) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))
  have hs : Slots c s (view m1) := by
    simp only [m0,m1,writeView]
    refine ⟨?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+112) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]),
          savedHere]
    · rw [savedHere]
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m0,m1] at hstart hlive hinput hstate hnow hsp hlink hcode wr0 image0 wr1
  let path : List (Fin 97) := [0, 1, 2]
  have run : Located c.base s path ∧ trace s path = (leadEvents c) ∧ (∀ o ∈ (leadEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,wr0,image0,wr1]
  let t := roll s path
  have mem : t.mem = m1 := by simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,wr0,image0,wr1]
  refine ⟨t,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact f1,?_,by rw [mem];exact hs⟩,?_,?_⟩,
    by rw [mem];exact (initialData e).keep e.geometry u1,by rw [mem]; exact u1⟩,?_,?_⟩
  · simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,wr0,image0,wr1]
  all_goals simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,wr0,image0,wr1]

end Libp2p.OnUnsubscribe.X86_64
