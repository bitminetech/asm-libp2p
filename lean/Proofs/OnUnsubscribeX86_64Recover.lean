import Proofs.OnUnsubscribeX86_64Removing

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

theorem recover (e : Boundary rights c s) (h : RemoveDone c s t i j) :
    ∃ u, Segment rights c.base t (recoverEvents c) u ∧ Skipping c s u i j := by
  have rack : Ready c (view t.mem) i :=
    ⟨h.rack.place,h.rack.which,h.rack.offset,h.rack.first,h.rack.total,h.rack.stride,h.rack.time,h.rack.duration⟩
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have val32 := h.rack.cellPos
  rw [← readView] at val32
  have grantval32 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inl rfl)))))
  have val48 := h.rack.remaining
  rw [← readView] at val48
  have grantval48 := (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have val80 := h.rack.peer
  rw [← readView] at val80
  have grantval80 := (e.reads (c.frame+80) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive loaded0 val32 grantval32 val48 grantval48 val80 grantval80
  let path : List (Fin 97) := [74, 75, 76]
  have run : Located c.base t path ∧ trace t path = (recoverEvents c) ∧ (∀ o ∈ (recoverEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recoverEvents,
      aipAt,astack,alive,loaded0,val32,grantval32,val48,grantval48,val80,grantval80]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recoverEvents,
      aipAt,astack,alive,loaded0,val32,grantval32,val48,grantval48,val80,grantval80]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨?_,by rw [mem];exact h.frame,?_,by rw [mem];exact h.saved⟩,?_,?_⟩,
    by rw [mem];exact rack,?_,?_,?_⟩,by rw [mem];exact h.prior⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recoverEvents,
      aipAt,astack,alive,loaded0,val32,grantval32,val48,grantval48,val80,grantval80]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recoverEvents,
      aipAt,astack,alive,loaded0,val32,grantval32,val48,grantval48,val80,grantval80] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recoverEvents,
      aipAt,astack,alive,loaded0,val32,grantval32,val48,grantval48,val80,grantval80]

end Libp2p.OnUnsubscribe.X86_64
