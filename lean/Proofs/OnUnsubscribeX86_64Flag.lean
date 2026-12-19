import Proofs.OnUnsubscribeX86_64Enter
import Proofs.OnUnsubscribeHistory
import Proofs.OnUnsubscribeX86_64Select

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

structure Flagged (c : Call) (s t : Cpu) (i : Nat) : Prop extends At  c s t (c.base+140) where
  header : Header c.a (view t.mem)
  prior : begun c.a (view s.mem) i (project c.a (view t.mem))
  cell : t.regs.rdi = word i
  topic : t.regs.rsi = c.a.topic i

theorem Slots.same (h : Slots c s m)
    (same : ∀ x, c.localWord x → n.read64 x = m.read64 x) : Slots c s n :=
  ⟨(same _ (.inl rfl)).trans h.state,
   (same _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))).trans h.now⟩

theorem savedData (e : Boundary rights c s) (h : Slots c s m)
    (w : ∀ y, covers x 8 y → c.a.writes y) : Slots c s (m.write64 x v) := by
  apply h.same
  intro y k
  exact (keepStore _ _ (fun z hx hy =>
    e.stackApart z (e.slot _ k z hy) (Args.writesData (w z hx)))).whole

theorem mark (e : Boundary rights c s) (h : Selected c s t i) (found : active c.a.q i) :
    ∃ u, Segment rights c.base t (flagEvents c i) u ∧ Flagged c s u i := by
  have data : ∃ j, active c.a.q j ∧ (c.a.topic i+8 = c.a.topic j+8 ∨ c.a.topic i+8 = c.a.topic j) :=
    ⟨i,found,.inl rfl⟩
  let a := (view t.mem).write64 (c.a.topic i+8) (cleared (c.a.q.topic i))
  have prior : begun c.a (view s.mem) i (project c.a a) := ⟨_,h.untouched.projectEq,rfl⟩
  have saved : Slots c s a := savedData e h.saved (fun _ => Args.edit e.geometry data)
  have header := setFlag e.geometry found h.fresh
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have aflags := h.flags
  have loaded0 := loaded e h.frame
  let w := poke t.mem (c.a.topic i+8) (cleared (c.a.q.topic i))
  have fr : Same c s w := Same.writeAt e h.frame (.inr data) _
  have val : view w = a := writeView _ _ _
  have grant0 := (e.writes (c.a.topic i+8) (.inr data))
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive acell atopic aflags loaded0 grant0
  let path : List (Fin 97) := [33, 34]
  have run : Located c.base t path ∧ trace t path = (flagEvents c i) ∧ (∀ o ∈ (flagEvents c i), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagEvents,w,BitVec.and_assoc,cleared,
      aipAt,astack,alive,acell,atopic,aflags,loaded0,grant0]
  let u := roll t path
  have mem : u.mem = w := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagEvents,w,BitVec.and_assoc,cleared,
      aipAt,astack,alive,acell,atopic,aflags,loaded0,grant0]
  have eq : (view u.mem) = a := by rw [mem];exact val
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact fr,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact header,by rw [eq];exact prior,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagEvents,w,BitVec.and_assoc,cleared,
      aipAt,astack,alive,acell,atopic,aflags,loaded0,grant0]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagEvents,w,BitVec.and_assoc,cleared,
      aipAt,astack,alive,acell,atopic,aflags,loaded0,grant0] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagEvents,w,BitVec.and_assoc,cleared,
      aipAt,astack,alive,acell,atopic,aflags,loaded0,grant0]

end Libp2p.OnUnsubscribe.X86_64
