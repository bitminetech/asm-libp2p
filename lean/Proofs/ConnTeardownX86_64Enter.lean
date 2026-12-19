import Models.ConnTeardownX86_64Events
import Proofs.ConnTeardownX86_64Begin

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem savedWord (e : Boundary rights c s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary rights c s) : Inputs c.a (view s.mem).read64 := by
  rw [← show read s.mem = (view s.mem).read64 from funext (readView _)]
  exact e.inputs

theorem enter (e : Boundary rights c s) :
    ∃ t, Segment rights c.base s (leadEvents c) t ∧ At c s t (c.base+42) ∧
      Untouched c.a (view s.mem) (view t.mem) := by
  have hstart := e.start
  have hlive := e.live
  have hinput := e.input
  have hstate := e.state
  have hactions := e.actions
  have hnow := e.now
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  let m0 := poke s.mem (c.frame+16) (c.a.state)
  have f0 : Same c s m0 := Same.writeAt e (Same.refl c s) (.inl ⟨16,by decide,by decide,by decide,rfl⟩) _
  have u0 : Untouched c.a (view s.mem) (view m0) :=
    (localUntouched e s.mem ⟨16,by decide,by decide,by decide,rfl⟩ _)
  have wr0 := (e.writes (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have image0 := loaded e f0
  let m1 := poke m0 (c.frame+24) (c.a.actions)
  have f1 : Same c s m1 := Same.writeAt e f0 (.inl ⟨24,by decide,by decide,by decide,rfl⟩) _
  have u1 : Untouched c.a (view s.mem) (view m1) :=
    u0.trans (localUntouched e m0 ⟨24,by decide,by decide,by decide,rfl⟩ _)
  have wr1 := (e.writes (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have image1 := loaded e f1
  have rd32 := (e.reads (c.a.now) (.inr (.inl .now)))
  have val32 : peek m1 (c.a.now) = c.a.q.now := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.now) (m:=(view s.mem)) (t:=(view m1))
      (fun x hx => u1 x (Args.readable e.geometry .now hx))).trans (initialData e).now
  let m2 := poke m1 (c.frame+32) (c.a.q.now)
  have f2 : Same c s m2 := Same.writeAt e f1 (.inl ⟨32,by decide,by decide,by decide,rfl⟩) _
  have u2 : Untouched c.a (view s.mem) (view m2) :=
    u1.trans (localUntouched e m1 ⟨32,by decide,by decide,by decide,rfl⟩ _)
  have wr2 := (e.writes (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have image2 := loaded e f2
  have rd40 := (e.reads (c.a.input) (.inr (.inl .input)))
  have val40 : peek m2 (c.a.input) = c.a.q.reason := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input) (m:=(view s.mem)) (t:=(view m2))
      (fun x hx => u2 x (Args.readable e.geometry .input hx))).trans (initialData e).reason
  let m3 := poke m2 (c.frame+40) (c.a.q.reason)
  have f3 : Same c s m3 := Same.writeAt e f2 (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _
  have u3 : Untouched c.a (view s.mem) (view m3) :=
    u2.trans (localUntouched e m2 ⟨40,by decide,by decide,by decide,rfl⟩ _)
  have wr3 := (e.writes (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have image3 := loaded e f3
  have rd48 := (e.reads (c.a.input+8) (.inr (.inl .offset)))
  have val48 : peek m3 (c.a.input+8) = word (conn c.a.q) := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input+8) (m:=(view s.mem)) (t:=(view m3))
      (fun x hx => u3 x (Args.readable e.geometry .offset hx))).trans (initialData e).offset
  let m4 := poke m3 (c.frame+48) (word (conn c.a.q))
  have f4 : Same c s m4 := Same.writeAt e f3 (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have u4 : Untouched c.a (view s.mem) (view m4) :=
    u3.trans (localUntouched e m3 ⟨48,by decide,by decide,by decide,rfl⟩ _)
  have wr4 := (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have image4 := loaded e f4
  have hs : Slots c s (view m4) := by
    simp only [m0,m1,m2,m3,m4,writeView]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+48) (c.frame+16) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+16) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+16) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+16) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+24) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+24) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+24) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+32) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+32) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+40) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedHere]
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m0,m1,m2,m3,m4] at hstart hlive hinput hstate hactions hnow hsp hlink hcode wr0 image0 wr1 image1 rd32 val32 wr2 image2 rd40 val40 wr3 image3 rd48 val48 wr4 image4
  let path : List (Fin 213) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  have run : Located c.base s path ∧ trace s path = (leadEvents c) ∧ (∀ o ∈ (leadEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,m2,m3,m4,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,wr0,image0,wr1,image1,rd32,val32,wr2,image2,rd40,val40,wr3,image3,rd48,val48,wr4,image4]
  let t := roll s path
  have mem : t.mem = m4 := by simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,m2,m3,m4,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,wr0,image0,wr1,image1,rd32,val32,wr2,image2,rd40,val40,wr3,image3,rd48,val48,wr4,image4]
  refine ⟨t,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem];exact f4,?_,by rw [mem];exact hs⟩,?_,?_⟩,
    by rw [mem];exact u4⟩
  · simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,m2,m3,m4,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,wr0,image0,wr1,image1,rd32,val32,wr2,image2,rd40,val40,wr3,image3,rd48,val48,wr4,image4]
  all_goals simp [t,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leadEvents,m0,m1,m2,m3,m4,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,wr0,image0,wr1,image1,rd32,val32,wr2,image2,rd40,val40,wr3,image3,rd48,val48,wr4,image4]

end Libp2p.ConnTeardown.X86_64
