import Proofs.PeerDownX86_64Gossip
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

theorem move (h : Held c s t) (live : u.ms = none)
    (mem : Stable c.owned s.mem u.mem)
    (regs : ScoreMeshLeave.X86_64.saved u = ScoreMeshLeave.X86_64.saved t) :
    Held c s u := ⟨live,mem,regs.trans h.saved⟩


theorem prepareAction (e : Boundary rights c s) (h : At c s t (c.base+36))
    (slots : Slots c s t.mem) :
    ∃ u, Segment rights c.base t (prepareActionEvents c) u ∧ Held c s u ∧ u.rip = c.base-92816 ∧ u.regs.rsp = (c.frame-8) ∧
      u.mem = (poke (poke (poke t.mem (c.frame) (80)) (c.frame+8) (8)) (c.frame-8) (c.base+66)) ∧ u.mxcsr = t.mxcsr ∧ ptr u = c.a.actions ∧ arg u = c.work := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g8_0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have d8_0 := storeStable (x:=c.frame) e h.stable (.inl (.inl rfl)) (80)
  have img8 := loaded e d8_0
  have g9_0 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have d9_0 := storeStable (x:=c.frame+8) e d8_0 (.inl (.inr (.inl rfl))) (8)
  have img9 := loaded e d9_0
  have g10_0 := (e.reads (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have g12_0 := (e.writes (c.frame-8) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))
  have d12_0 := storeStable (x:=c.frame-8) e d9_0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (c.base+66)
  have canonicalAt := e.actionPC
  have acts : peek (poke (poke t.mem (c.frame) (80)) (c.frame+8) (8)) (c.frame+64) = c.a.actions := by
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.frame+64) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+64) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img acts g8_0 img8 g9_0 img9 g10_0 g12_0 canonicalAt
  let path : List (Fin 69) := [8, 9, 10, 11, 12]
  have run : Located c.base t path ∧ trace t path = prepareActionEvents c ∧ (∀ o ∈ prepareActionEvents c, permits rights o) := by
    simp [path,trace,Located,roll,prepareActionEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,g8_0,img8,g9_0,img9,g10_0,g12_0,canonicalAt]
  let u := roll t path
  have memory : u.mem = (poke (poke (poke t.mem (c.frame) (80)) (c.frame+8) (8)) (c.frame-8) (c.base+66)) := by
    simp [u,path,trace,Located,roll,prepareActionEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,g8_0,img8,g9_0,img9,g10_0,g12_0,canonicalAt]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d12_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,prepareActionEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,g8_0,img8,g9_0,img9,g10_0,g12_0,canonicalAt]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),held,?_,?_,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,prepareActionEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,acts,g8_0,img8,g9_0,img9,g10_0,g12_0,canonicalAt]

end Libp2p.PeerDown.X86_64
