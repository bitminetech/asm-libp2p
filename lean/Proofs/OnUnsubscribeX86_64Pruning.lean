import Proofs.OnUnsubscribeX86_64Position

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

structure Pruning (c : Call) (s t : Cpu) (i j : Nat) : Prop extends Held c s t where
  rack : Pending c (view t.mem) i j
  prior : beforeRow c s i j (project c.a (view t.mem))
  site : PruneSite c t

structure PruneDone (c : Call) (s t : Cpu) (i j : Nat) : Prop extends At c s t (c.base+291) where
  rack : Pending c (view t.mem) i j
  prior : afterPrune c s i j (project c.a (view t.mem))

theorem invokePrune (e : Boundary rights c s) (h : Joined c s t i j) :
    ∃ u, Segment rights c.base t (pruneEvents c) u ∧ Pruning c s u i j := by
  have item1 : c.localWord (c.frame+32) := (.inr (.inr (.inl rfl)))
  let a1 := (view t.mem).write64 (c.frame+32) (c.a.cell i j)
  have intact1 : Untouched c.a (view t.mem) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view t.mem) a1 := intact1
  let w1 := poke t.mem (c.frame+32) (c.a.cell i j)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView]
  have item2 : c.localWord (c.frame+48) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let a2 := a1.write64 (c.frame+48) (word (c.a.q.peers - j))
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a (view t.mem) a2 := (intact1.trans intact2)
  let w2 := poke w1 (c.frame+48) (word (c.a.q.peers - j))
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have eq2 : view w2 = a2 := by simp only [w1,a1,w2,a2,writeView]
  have item3 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let a3 := a2.write64 (c.frame+80) (word j)
  have intact3 : Untouched c.a a2 a3 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item3 _ hx) hy)
  have data3 : Untouched c.a (view t.mem) a3 := ((intact1.trans intact2).trans intact3)
  let w3 := poke w2 (c.frame+80) (word j)
  have ok3 : Same c s w3 := Same.writeAt e ok2 (.inl item3) _
  have eq3 : view w3 = a3 := by simp only [w1,a1,w2,a2,w3,a3,writeView]
  have val65 : a3.read64 (c.frame+16) = c.a.state := by
    unfold a3 a2 a1
    rw [savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+48) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+32) (c.frame+16) _ (.inr (.inr (.inl rfl))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
    exact h.saved.state
  rw [← eq3] at val65
  rw [← readView] at val65
  have item4 : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))
  let a4 := a3.write64 (c.frame-8) (c.pruneRet)
  have intact4 : Untouched c.a a3 a4 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item4 _ hx) hy)
  have data4 : Untouched c.a (view t.mem) a4 := (((intact1.trans intact2).trans intact3).trans intact4)
  let w4 := poke w3 (c.frame-8) (c.pruneRet)
  have ok4 : Same c s w4 := Same.writeAt e ok3 (.inl item4) _
  have eq4 : view w4 = a4 := by simp only [w1,a1,w2,a2,w3,a3,w4,a4,writeView]
  have saved : Slots c s a4 := by
    unfold a4 a3 a2 a1
    refine ⟨?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame-8) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+16) _ (.inr (.inr (.inl rfl))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame-8) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+112) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.now
  have rack : Pending c a4 i j := by
    unfold a4 a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame-8) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+24) _ (.inr (.inr (.inl rfl))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame-8) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+88) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame-8) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+72) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame-8) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+56) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame-8) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+64) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame-8) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+40) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.stride
    · rw [savedWord e _ (c.frame-8) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+96) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.time
    · rw [savedWord e _ (c.frame-8) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+104) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.duration
    · rw [savedWord e _ (c.frame-8) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame-8) (c.frame+48) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+48) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame-8) (c.frame+80) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
  have prior : beforeRow c s i j (project c.a a4) := by
    rw [← data4.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have aindex := h.index
  have aremaining := h.remaining
  have loaded0 := loaded e h.frame
  have wr1 := (e.writes (c.frame+32) (.inl item1))
  have im1 := loaded e ok1
  have wr2 := (e.writes (c.frame+48) (.inl item2))
  have im2 := loaded e ok2
  have wr3 := (e.writes (c.frame+80) (.inl item3))
  have im3 := loaded e ok3
  have gr65 := (e.reads (c.frame+16) (.inl (.inl rfl)))
  have wr4 := (e.writes (c.frame-8) (.inl item4))
  have im4 := loaded e ok4
  have callee := e.prunePC
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,w1,a1,w2,a2,w3,a3,w4,a4,Args.stride] at aipAt astack alive acell aindex aremaining loaded0 wr1 im1 wr2 im2 wr3 im3 gr65 val65 wr4 im4 callee
  let path : List (Fin 97) := [62, 63, 64, 65, 66, 67]
  have run : Located c.base t path ∧ trace t path = (pruneEvents c) ∧ (∀ o ∈ (pruneEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      pruneEvents,w1,a1,w2,a2,w3,a3,w4,a4,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,wr1,im1,wr2,im2,wr3,im3,gr65,val65,wr4,im4,callee]
  let u := roll t path
  have mem : u.mem = w4 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      pruneEvents,w1,a1,w2,a2,w3,a3,w4,a4,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,wr1,im1,wr2,im2,wr3,im3,gr65,val65,wr4,im4,callee]
  have eq : (view u.mem) = a4 := by rw [mem]; exact eq4
  have stack : u.regs.rsp = c.frame-8 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      pruneEvents,w1,a1,w2,a2,w3,a3,w4,a4,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,wr1,im1,wr2,im2,wr3,im3,gr65,val65,wr4,im4,callee]
  have link : ret u = c.pruneRet := by rw [ret,mem,stack];exact localRead _ _ _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem];exact ok4,?_,by rw [eq];exact saved⟩,
    by rw [eq];exact rack,by rw [eq];exact prior,⟨?_,stack,link,?_,?_⟩⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      pruneEvents,w1,a1,w2,a2,w3,a3,w4,a4,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,wr1,im1,wr2,im2,wr3,im3,gr65,val65,wr4,im4,callee]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      pruneEvents,w1,a1,w2,a2,w3,a3,w4,a4,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,wr1,im1,wr2,im2,wr3,im3,gr65,val65,wr4,im4,callee] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      pruneEvents,w1,a1,w2,a2,w3,a3,w4,a4,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,wr1,im1,wr2,im2,wr3,im3,gr65,val65,wr4,im4,callee]

end Libp2p.OnUnsubscribe.X86_64
