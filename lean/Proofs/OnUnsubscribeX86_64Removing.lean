import Proofs.OnUnsubscribeX86_64Pruning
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

structure Removing (c : Call) (s t : Cpu) (i j : Nat) : Prop extends Held c s t where
  rack : Pending c (view t.mem) i j
  prior : afterPrune c s i j (project c.a (view t.mem))
  site : RemoveSite c i j t

structure RemoveDone (c : Call) (s t : Cpu) (i j : Nat) : Prop extends At c s t (c.base+323) where
  rack : Pending c (view t.mem) i j
  prior : beforeRow c s i (j+1) (project c.a (view t.mem))

theorem invokeRemove (e : Boundary rights c s) (h : PruneDone c s t i j) :
    ∃ u, Segment rights c.base t (leaveEvents c) u ∧ Removing c s u i j := by
  have val68 : (view t.mem).read64 (c.frame+32) = c.a.cell i j := by
    skip
    exact h.rack.cellPos
  rw [← readView] at val68
  have val69 : (view t.mem).read64 (c.frame+24) = c.a.topic i := by
    skip
    exact h.rack.place
  rw [← readView] at val69
  have val71 : (view t.mem).read64 (c.frame+16) = c.a.state := by
    skip
    exact h.saved.state
  rw [← readView] at val71
  have item1 : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))
  let a1 := (view t.mem).write64 (c.frame-8) (c.removeRet)
  have intact1 : Untouched c.a (view t.mem) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view t.mem) a1 := intact1
  let w1 := poke t.mem (c.frame-8) (c.removeRet)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView]
  have saved : Slots c s a1 := by
    unfold a1
    refine ⟨?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame-8) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame-8) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.now
  have rack : Pending c a1 i j := by
    unfold a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame-8) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame-8) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame-8) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame-8) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame-8) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame-8) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.stride
    · rw [savedWord e _ (c.frame-8) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.time
    · rw [savedWord e _ (c.frame-8) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.duration
    · rw [savedWord e _ (c.frame-8) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.cellPos
    · rw [savedWord e _ (c.frame-8) (c.frame+48) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.remaining
    · rw [savedWord e _ (c.frame-8) (c.frame+80) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.peer
  have prior : afterPrune c s i j (project c.a a1) := by
    rw [← data1.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have gr68 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inl rfl)))))
  have gr69 := (e.reads (c.frame+24) (.inl (.inr (.inl rfl))))
  have gr71 := (e.reads (c.frame+16) (.inl (.inl rfl)))
  have wr1 := (e.writes (c.frame-8) (.inl item1))
  have im1 := loaded e ok1
  have callee := e.removePC
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,w1,a1,Args.stride] at aipAt astack alive loaded0 gr68 val68 gr69 val69 gr71 val71 wr1 im1 callee
  let path : List (Fin 97) := [68, 69, 70, 71, 72, 73]
  have run : Located c.base t path ∧ trace t path = (leaveEvents c) ∧ (∀ o ∈ (leaveEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leaveEvents,w1,a1,Args.stride,Call.removeRet,
      aipAt,astack,alive,loaded0,gr68,val68,gr69,val69,gr71,val71,wr1,im1,callee]
  let u := roll t path
  have mem : u.mem = w1 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leaveEvents,w1,a1,Args.stride,Call.removeRet,
      aipAt,astack,alive,loaded0,gr68,val68,gr69,val69,gr71,val71,wr1,im1,callee]
  have eq : (view u.mem) = a1 := by rw [mem]; exact eq1
  have stack : u.regs.rsp = c.frame-8 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leaveEvents,w1,a1,Args.stride,Call.removeRet,
      aipAt,astack,alive,loaded0,gr68,val68,gr69,val69,gr71,val71,wr1,im1,callee]
  have link : ret u = c.removeRet := by rw [ret,mem,stack];exact localRead _ _ _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem];exact ok1,?_,by rw [eq];exact saved⟩,
    by rw [eq];exact rack,by rw [eq];exact prior,⟨?_,stack,link,?_,?_ ,?_,?_⟩⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leaveEvents,w1,a1,Args.stride,Call.removeRet,
      aipAt,astack,alive,loaded0,gr68,val68,gr69,val69,gr71,val71,wr1,im1,callee]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leaveEvents,w1,a1,Args.stride,Call.removeRet,
      aipAt,astack,alive,loaded0,gr68,val68,gr69,val69,gr71,val71,wr1,im1,callee] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      leaveEvents,w1,a1,Args.stride,Call.removeRet,
      aipAt,astack,alive,loaded0,gr68,val68,gr69,val69,gr71,val71,wr1,im1,callee]

end Libp2p.OnUnsubscribe.X86_64
