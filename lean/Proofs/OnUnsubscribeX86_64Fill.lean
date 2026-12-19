import Models.OnUnsubscribeX86_64Parts
import Proofs.OnUnsubscribeX86_64Flag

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

structure Table (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers

structure Layout (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride

structure Ready (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride
  time : m.read64 (c.frame+96) = c.a.q.now
  duration : m.read64 (c.frame+104) = c.a.q.duration

structure Pending (c : Call) (m : Arm64.Memory) (i j : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride
  time : m.read64 (c.frame+96) = c.a.q.now
  duration : m.read64 (c.frame+104) = c.a.q.duration
  cellPos : m.read64 (c.frame+32) = c.a.cell i j
  remaining : m.read64 (c.frame+48) = word (c.a.q.peers - j)
  peer : m.read64 (c.frame+80) = word j

structure Broadcast (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  zero80 : m.read64 (c.frame+80) = 0#64
  zero88 : m.read64 (c.frame+88) = 0#64
  zero96 : m.read64 (c.frame+96) = 0#64

structure Filled (c : Call) (s t : Cpu) (i : Nat) : Prop extends At  c s t (c.base+187) where
  header : Header c.a (view t.mem)
  prior : begun c.a (view s.mem) i (project c.a (view t.mem))
  rack : Table c (view t.mem) i
  cell : t.regs.rdi = word i
  ptr : t.regs.r8 = c.a.state
  remaining : t.regs.r9 = word c.a.q.peers

theorem fill1 (e : Boundary rights c s) (h : Flagged c s t i) :
    ∃ u, Segment rights c.base t (tableEvents c) u ∧ Filled c s u i := by
  have item1 : c.localWord (c.frame+24) := (.inr (.inl rfl))
  let a1 := (view t.mem).write64 (c.frame+24) (c.a.topic i)
  have intact1 : Untouched c.a (view t.mem) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view t.mem) a1 := intact1
  have header1 := h.header.keep e.geometry data1
  let w1 := poke t.mem (c.frame+24) (c.a.topic i)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView]
  have item2 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let a2 := a1.write64 (c.frame+88) (word i)
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a (view t.mem) a2 := (intact1.trans intact2)
  have header2 := h.header.keep e.geometry data2
  let w2 := poke w1 (c.frame+88) (word i)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have eq2 : view w2 = a2 := by simp only [w1,a1,w2,a2,writeView]
  have val37 : a2.read64 (c.frame+16) = c.a.state := by
    unfold a2 a1
    rw [savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
        savedWord e _ (c.frame+24) (c.frame+16) _ (.inr (.inl rfl)) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
    exact h.saved.state
  rw [← eq2] at val37
  rw [← readView] at val37
  have item3 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let a3 := a2.write64 (c.frame+72) (c.a.topic i - c.a.state)
  have intact3 : Untouched c.a a2 a3 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item3 _ hx) hy)
  have data3 : Untouched c.a (view t.mem) a3 := ((intact1.trans intact2).trans intact3)
  have header3 := h.header.keep e.geometry data3
  let w3 := poke w2 (c.frame+72) (c.a.topic i - c.a.state)
  have ok3 : Same c s w3 := Same.writeAt e ok2 (.inl item3) _
  have eq3 : view w3 = a3 := by simp only [w1,a1,w2,a2,w3,a3,writeView]
  have val40 := header3.start
  rw [← eq3] at val40
  rw [← readView] at val40
  have item4 : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  let a4 := a3.write64 (c.frame+56) (word c.a.peerStart)
  have intact4 : Untouched c.a a3 a4 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item4 _ hx) hy)
  have data4 : Untouched c.a (view t.mem) a4 := (((intact1.trans intact2).trans intact3).trans intact4)
  have header4 := h.header.keep e.geometry data4
  let w4 := poke w3 (c.frame+56) (word c.a.peerStart)
  have ok4 : Same c s w4 := Same.writeAt e ok3 (.inl item4) _
  have eq4 : view w4 = a4 := by simp only [w1,a1,w2,a2,w3,a3,w4,a4,writeView]
  have val42 := header4.peers
  rw [← eq4] at val42
  rw [← readView] at val42
  have item5 : c.localWord (c.frame+64) := (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let a5 := a4.write64 (c.frame+64) (word c.a.q.peers)
  have intact5 : Untouched c.a a4 a5 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item5 _ hx) hy)
  have data5 : Untouched c.a (view t.mem) a5 := ((((intact1.trans intact2).trans intact3).trans intact4).trans intact5)
  have header5 := h.header.keep e.geometry data5
  let w5 := poke w4 (c.frame+64) (word c.a.q.peers)
  have ok5 : Same c s w5 := Same.writeAt e ok4 (.inl item5) _
  have eq5 : view w5 = a5 := by simp only [w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,writeView]
  have saved : Slots c s a5 := by
    unfold a5 a4 a3 a2 a1
    refine ⟨?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+64) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+16) _ (.inr (.inl rfl)) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+64) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+112) _ (.inr (.inl rfl)) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Table c a5 i := by
    unfold a5 a4 a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+64) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : begun c.a (view s.mem) i (project c.a a5) := by
    rw [← data5.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have loaded0 := loaded e h.frame
  have wr1 := (e.writes (c.frame+24) (.inl item1))
  have im1 := loaded e ok1
  have wr2 := (e.writes (c.frame+88) (.inl item2))
  have im2 := loaded e ok2
  have gr37 := (e.reads (c.frame+16) (.inl (.inl rfl)))
  have wr3 := (e.writes (c.frame+72) (.inl item3))
  have im3 := loaded e ok3
  have gr40 := (e.reads (c.a.state+1328) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have wr4 := (e.writes (c.frame+56) (.inl item4))
  have im4 := loaded e ok4
  have gr42 := (e.reads (c.a.state+1336) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have wr5 := (e.writes (c.frame+64) (.inl item5))
  have im5 := loaded e ok5
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,Args.stride] at aipAt astack alive acell atopic loaded0 wr1 im1 wr2 im2 gr37 val37 wr3 im3 gr40 val40 wr4 im4 gr42 val42 wr5 im5
  let path : List (Fin 97) := [35, 36, 37, 38, 39, 40, 41, 42, 43]
  have run : Located c.base t path ∧ trace t path = (tableEvents c) ∧ (∀ o ∈ (tableEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,atopic,loaded0,wr1,im1,wr2,im2,gr37,val37,wr3,im3,gr40,val40,wr4,im4,gr42,val42,wr5,im5]
  let u := roll t path
  have mem : u.mem = w5 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,atopic,loaded0,wr1,im1,wr2,im2,gr37,val37,wr3,im3,gr40,val40,wr4,im4,gr42,val42,wr5,im5]
  have eq : (view u.mem) = a5 := by rw [mem]; exact eq5
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact ok5,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact header5,by rw [eq];exact prior,by rw [eq];exact rack,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,atopic,loaded0,wr1,im1,wr2,im2,gr37,val37,wr3,im3,gr40,val40,wr4,im4,gr42,val42,wr5,im5]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,atopic,loaded0,wr1,im1,wr2,im2,gr37,val37,wr3,im3,gr40,val40,wr4,im4,gr42,val42,wr5,im5] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,Args.stride,shiftLeft,zero,Value.writeView,show Value.trunc .d 0#64 = 0#64 from rfl,
      aipAt,astack,alive,acell,atopic,loaded0,wr1,im1,wr2,im2,gr37,val37,wr3,im3,gr40,val40,wr4,im4,gr42,val42,wr5,im5]

end Libp2p.OnUnsubscribe.X86_64
