import Proofs.OnUnsubscribeX86_64Column

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

structure Limits (c : Call) (s t : Cpu) (i : Nat) : Prop extends At  c s t (c.base+247) where
  header : Header c.a (view t.mem)
  prior : begun c.a (view s.mem) i (project c.a (view t.mem))
  rack : Ready c (view t.mem) i
  cell : t.regs.rdi = c.a.cell i 0
  index : t.regs.rcx = 0#64
  remaining : t.regs.r9 = word c.a.q.peers

theorem fill3 (e : Boundary rights c s) (h : Column c s t i) :
    ∃ u, Segment rights c.base t (limitsEvents c) u ∧ Limits c s u i := by
  have val51 : (view t.mem).read64 (c.frame+112) = c.a.now := by
    skip
    exact h.saved.now
  rw [← readView] at val51
  have val52 := h.header.now
  rw [← readView] at val52
  have item1 : c.localWord (c.frame+96) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let a1 := (view t.mem).write64 (c.frame+96) (c.a.q.now)
  have intact1 : Untouched c.a (view t.mem) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view t.mem) a1 := intact1
  have header1 := h.header.keep e.geometry data1
  let w1 := poke t.mem (c.frame+96) (c.a.q.now)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView]
  have val54 := header1.duration
  rw [← eq1] at val54
  rw [← readView] at val54
  have item2 : c.localWord (c.frame+104) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  let a2 := a1.write64 (c.frame+104) (c.a.q.duration)
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a (view t.mem) a2 := (intact1.trans intact2)
  have header2 := h.header.keep e.geometry data2
  let w2 := poke w1 (c.frame+104) (c.a.q.duration)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have eq2 : view w2 = a2 := by simp only [w1,a1,w2,a2,writeView]
  have saved : Slots c s a2 := by
    unfold a2 a1
    refine ⟨?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+104) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+104) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Ready c a2 i := by
    unfold a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+104) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+104) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame+104) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+104) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+104) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame+104) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.stride
    · rw [savedWord e _ (c.frame+104) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : begun c.a (view s.mem) i (project c.a a2) := by
    rw [← data2.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have aptr := h.ptr
  have aremaining := h.remaining
  have loaded0 := loaded e h.frame
  have gr51 := (e.reads (c.frame+112) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))
  have gr52 := (e.reads (c.a.now) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have wr1 := (e.writes (c.frame+96) (.inl item1))
  have im1 := loaded e ok1
  have gr54 := (e.reads (c.a.state+840) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have wr2 := (e.writes (c.frame+104) (.inl item2))
  have im2 := loaded e ok2
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,w1,a1,w2,a2,Args.stride] at aipAt astack alive acell aptr aremaining loaded0 gr51 val51 gr52 val52 wr1 im1 gr54 val54 wr2 im2
  let path : List (Fin 97) := [51, 52, 53, 54, 55, 56]
  have run : Located c.base t path ∧ trace t path = (limitsEvents c) ∧ (∀ o ∈ (limitsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      limitsEvents,w1,a1,w2,a2,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,gr51,val51,gr52,val52,wr1,im1,gr54,val54,wr2,im2]
  let u := roll t path
  have mem : u.mem = w2 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      limitsEvents,w1,a1,w2,a2,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,gr51,val51,gr52,val52,wr1,im1,gr54,val54,wr2,im2]
  have eq : (view u.mem) = a2 := by rw [mem]; exact eq2
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact ok2,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact header2,by rw [eq];exact prior,by rw [eq];exact rack,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      limitsEvents,w1,a1,w2,a2,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,gr51,val51,gr52,val52,wr1,im1,gr54,val54,wr2,im2]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      limitsEvents,w1,a1,w2,a2,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,gr51,val51,gr52,val52,wr1,im1,gr54,val54,wr2,im2] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      limitsEvents,w1,a1,w2,a2,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,gr51,val51,gr52,val52,wr1,im1,gr54,val54,wr2,im2]

end Libp2p.OnUnsubscribe.X86_64
