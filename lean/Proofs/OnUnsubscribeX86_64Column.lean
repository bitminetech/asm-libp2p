import Proofs.OnUnsubscribeX86_64Fill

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

structure Column (c : Call) (s t : Cpu) (i : Nat) : Prop extends At  c s t (c.base+220) where
  header : Header c.a (view t.mem)
  prior : begun c.a (view s.mem) i (project c.a (view t.mem))
  rack : Layout c (view t.mem) i
  cell : t.regs.rdi = c.a.cell i 0
  ptr : t.regs.r8 = c.a.state
  remaining : t.regs.r9 = word c.a.q.peers

theorem fill2 (e : Boundary rights c s) (h : Filled c s t i) :
    ∃ u, Segment rights c.base t (columnEvents c) u ∧ Column c s u i := by
  have val44 := h.header.count
  rw [← readView] at val44
  have item1 : c.localWord (c.frame+40) := (.inr (.inr (.inr (.inl rfl))))
  let a1 := (view t.mem).write64 (c.frame+40) (c.a.stride)
  have intact1 : Untouched c.a (view t.mem) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view t.mem) a1 := intact1
  have header1 := h.header.keep e.geometry data1
  let w1 := poke t.mem (c.frame+40) (c.a.stride)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView]
  have val47 := header1.matrix
  rw [← eq1] at val47
  rw [← readView] at val47
  have saved : Slots c s a1 := by
    unfold a1
    refine ⟨?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+40) (c.frame+16) _ (.inr (.inr (.inr (.inl rfl)))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+40) (c.frame+112) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Layout c a1 i := by
    unfold a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+40) (c.frame+24) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+40) (c.frame+88) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame+40) (c.frame+72) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+40) (c.frame+56) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+40) (c.frame+64) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.total
    · rw [savedHere]
  have prior : begun c.a (view s.mem) i (project c.a a1) := by
    rw [← data1.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have aptr := h.ptr
  have aremaining := h.remaining
  have loaded0 := loaded e h.frame
  have plus1 : word c.a.matrix + c.a.state = c.a.state + word c.a.matrix := BitVec.add_comm _ _
  have plus2 : (word i <<< 6) + (c.a.state + word c.a.matrix) =
      c.a.state + (word c.a.matrix + (word i <<< 6)) := by rw [BitVec.add_comm,BitVec.add_assoc]
  have gr44 := (e.reads (c.a.state+1352) (.inr (.inr (.inl rfl))))
  have wr1 := (e.writes (c.frame+40) (.inl item1))
  have im1 := loaded e ok1
  have gr47 := (e.reads (c.a.state+1360) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,w1,a1,Args.stride] at aipAt astack alive acell aptr aremaining loaded0 plus1 plus2 gr44 val44 wr1 im1 gr47 val47
  let path : List (Fin 97) := [44, 45, 46, 47, 48, 49, 50]
  have run : Located c.base t path ∧ trace t path = (columnEvents c) ∧ (∀ o ∈ (columnEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,w1,a1,Args.stride,Args.cell,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,plus1,plus2,gr44,val44,wr1,im1,gr47,val47]
  let u := roll t path
  have mem : u.mem = w1 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,w1,a1,Args.stride,Args.cell,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,plus1,plus2,gr44,val44,wr1,im1,gr47,val47]
  have eq : (view u.mem) = a1 := by rw [mem]; exact eq1
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact ok1,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact header1,by rw [eq];exact prior,by rw [eq];exact rack,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,w1,a1,Args.stride,Args.cell,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,plus1,plus2,gr44,val44,wr1,im1,gr47,val47]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,w1,a1,Args.stride,Args.cell,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,plus1,plus2,gr44,val44,wr1,im1,gr47,val47] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,w1,a1,Args.stride,Args.cell,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,plus1,plus2,gr44,val44,wr1,im1,gr47,val47]

end Libp2p.OnUnsubscribe.X86_64
