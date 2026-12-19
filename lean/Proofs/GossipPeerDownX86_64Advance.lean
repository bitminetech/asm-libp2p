import Proofs.GossipPeerDownX86_64Row
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000


variable {cell topic count : Word} {row : Row}

theorem remaining (e : Boundary rights c s) (slots : Slots c s m cell topic count) :
    peek (poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) = count := by
  rw [loadStore (m:=poke (m) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [loadStore (m:=m) (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  exact slots.left

theorem advancedSlots (e : Boundary rights c s) (slots : Slots c s m cell topic count) :
    Slots c s (poke (poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) (count-1)) (cell+64) (topic+456) (count-1) := by
  constructor
  · rw [loadStore (m:=poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.stack) e (.inl (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+32) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.time
  · rw [loadStore (m:=poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+16) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+32) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.cfg
  · rw [loadStore (m:=poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_pos rfl]
  · rw [loadStore (m:=poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+32) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]
  · rw [loadStore (m:=poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+40) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]

theorem advancing (e : Boundary rights c s) (cell topic count : Word) :
    Stable c.stackBytes m (poke (poke (poke (m) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) (count-1)) := by
  have d0 := unchanged m c.stackBytes
  have d1 := d0.word (p:=c.frame+32) (v:=cell+64) (fun b hb => e.slot _ (.inr (.inr (.inr (.inl rfl)))) b hb)
  have d2 := d1.word (p:=c.frame+40) (v:=topic+456) (fun b hb => e.slot _ (.inr (.inr (.inr (.inr (.inl rfl))))) b hb)
  have d3 := d2.word (p:=c.frame+24) (v:=count-1) (fun b hb => e.slot _ (.inr (.inr (.inl rfl))) b hb)
  exact d3

theorem advanced (e : Boundary rights c s)
    (h : At c s t (c.base+211))
    (cellAt : ptr t = cell) (topicAt : arg t = topic)
    (slots : Slots c s t.mem cell topic count) :
    ∃ u, Segment rights c.base t (advance c) u ∧ At c s u (c.base+63) ∧
      u.mem = poke (poke (poke (t.mem) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) (count-1) ∧ u.mxcsr = t.mxcsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 63 (by decide)
  have left := remaining e slots
  have a0 := storeStable (x:=c.frame+32) e h.stable (.inl (.inr (.inr (.inr (.inl rfl))))) (cell+64)
  have i0 := loaded e a0
  have a1 := storeStable (x:=c.frame+40) e a0 (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (topic+456)
  have i1 := loaded e a1
  have a2 := storeStable (x:=c.frame+24) e a1 (.inl (.inr (.inr (.inl rfl)))) (count-1)
  have i2 := loaded e a2
  have stable := a2
  have g52_0 := (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have g53_0 := (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have g54_0 := (e.reads (c.frame+24) (.inl (.inr (.inr (.inl rfl)))))
  have g56_0 := (e.writes (c.frame+24) (.inl (.inr (.inr (.inl rfl)))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img left i0 i1 i2 cellAt topicAt canon g52_0 g53_0 g54_0 g56_0
  let path : List (Fin 61) := [50, 51, 52, 53, 54, 55, 56, 57]
  have run : Located c.base t path ∧ trace t path = advance c ∧ (∀ o ∈ advance c, permits rights o) := by
    simp [path,trace,Located,roll,advance,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,i0,i1,i2,cellAt,topicAt,canon,g52_0,g53_0,g54_0,g56_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke (poke (poke (t.mem) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) (count-1) := by
        simp [u,path,trace,Located,roll,advance,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,i0,i1,i2,cellAt,topicAt,canon,g52_0,g53_0,g54_0,g56_0]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,advance,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,i0,i1,i2,cellAt,topicAt,canon,g52_0,g53_0,g54_0,g56_0]
    all_goals simp [u,path,trace,Located,roll,advance,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,i0,i1,i2,cellAt,topicAt,canon,g52_0,g53_0,g54_0,g56_0]
  · simp [u,path,trace,Located,roll,advance,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,i0,i1,i2,cellAt,topicAt,canon,g52_0,g53_0,g54_0,g56_0]

end Libp2p.GossipPeerDown.X86_64
