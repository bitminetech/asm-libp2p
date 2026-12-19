import Proofs.CtlPruneX86_64Update

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

structure Advanced (c : Call) (s t : Cpu) (pos : Nat) (f : Fields) : Prop extends
    At c s t (c.base+169) (pos+(answer c pos).next.toNat) f where
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8
  reply : Reply c pos (view t.mem)
  old : t.regs.rdi = c.a.cursor pos
  field : t.regs.r8 = (answer c pos).key >>> 3
  wire : t.regs.r9 = (answer c pos).key &&& 7
  value : t.regs.r10 = (answer c pos).value

theorem advance (e : Boundary rights c s) (h : Checked c s t pos f)
    (found : (answer c pos).found = 1)
    (bound : pos+(answer c pos).next.toNat ≤ c.a.q.input.length) :
    ∃ u, Segment rights c.base t (advanceEvents c) u ∧ Advanced c s u pos f := by
  have pc := h.ipAt
  rw [if_pos found] at pc
  have item1 : c.localWord (c.frame+40) := (.inr (.inr (.inr (.inl rfl))))
  let a1 := (view t.mem).write64 (c.frame+40) (c.a.cursor pos + (answer c pos).next)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view t.mem) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  have reply1 : Reply c pos a1 := Reply.temp e h.reply item1 (low40 c) _
  let w1 := poke t.mem (c.frame+40) (c.a.cursor pos + (answer c pos).next)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have item2 : c.localWord (c.frame+48) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let a2 := a1.write64 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)
  have still2 : Inputs c.a a2.read64 a2.read8 :=
    (show Untouched c.a a1 a2 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)).inputs e.geometry still1
  have reply2 : Reply c pos a2 := Reply.temp e reply1 item2 (low48 c) _
  let w2 := poke w1 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have val40 := h.saved.cursor
  rw [← readView] at val40
  have grantval40 := (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have val48 := h.saved.left
  rw [← readView] at val48
  have grantval48 := (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have val120 := h.reply.step
  rw [← readView] at val120
  have grantval120 := (e.reads (c.frame+120) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))))
  have write1 := (e.writes (c.frame+40) (.inl item1))
  have code1 := loaded e ok1
  have write2 := (e.writes (c.frame+48) (.inl item2))
  have code2 := loaded e ok2
  have eq2 : view w2 = a2 := by simp only [w1,w2,a1,a2,writeView]
  have val88 := reply2.field
  rw [← eq2,← readView] at val88
  have grantval88 := (e.reads (c.frame+88) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have val96 := reply2.wire
  rw [← eq2,← readView] at val96
  have grantval96 := (e.reads (c.frame+96) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))
  have val104 := reply2.value
  rw [← eq2,← readView] at val104
  have grantval104 := (e.reads (c.frame+104) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,w1,w2,a1,a2] at aipAt astack alive loaded0 val40 grantval40 val48 grantval48 val120 grantval120 write1 code1 write2 code2 val88 grantval88 val96 grantval96 val104 grantval104
  let path : List (Fin 103) := [24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
  have run : Located c.base t path ∧ trace t path = advanceEvents c ∧ (∀ o ∈ advanceEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      advanceEvents,w1,w2,a1,a2,
      aipAt,astack,alive,loaded0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]
  let u := roll t path
  have mem : u.mem = w2 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      advanceEvents,w1,w2,a1,a2,
      aipAt,astack,alive,loaded0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]
  have eq : (view u.mem) = a2 := by
    rw [mem]
    simp only [w1,a1,w2,a2,writeView]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact ok2,?_,
    by rw [eq]; exact h.saved.moveWords e bound⟩,?_,?_⟩,
    by rw [eq]; exact still2,by rw [eq]; exact reply2,?_,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      advanceEvents,w1,w2,a1,a2,
      aipAt,astack,alive,loaded0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      advanceEvents,w1,w2,a1,a2,
      aipAt,astack,alive,loaded0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      advanceEvents,w1,w2,a1,a2,
      aipAt,astack,alive,loaded0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]

end Libp2p.CtlPrune.X86_64
