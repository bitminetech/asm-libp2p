import Proofs.HeapFreeX86_64Memory

namespace Libp2p.HeapFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open PeerEvict.X86_64 (Stable carry zeroCompare)
open VarintPut.X86_64 (Observation Region)
open McSent.X86_64 (shiftLeft shiftFromCL)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {k : Block} {m n : Mem}


theorem checkProbe1 (e : Boundary r b s q) (h : Loop b s t q k 82)
    (hd : Header q k.buddy) (tagged : read t.mem (s.regs.rdi+word (q.start+k.buddy)) = q.tag k.buddy)
    (cond : q.tag k.buddy ≠ freeTag k.order) :
    ∃ u, Checked r b s q t (probe b s.regs.rdi q k) u ∧ Loop b s u q k 161 ∧
      u.regs.r11 = word k.buddy ∧ u.mem = t.mem := by
  have im := loaded e h.intact
  unfold read at tagged
  let xs : List (Fin 51) := [17, 18, 19, 20, 21]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have here : t.rip = b+82#64 := h.pc
  have stepPC : word 82 = 82#64 := rfl
  have ob17 (z : Cpu) : observationAt z 17 = ⟨z.rip,3,none,none⟩ := rfl
  have ob18 (z : Cpu) : observationAt z 18 = ⟨z.rip,3,none,none⟩ := rfl
  have ob19 (z : Cpu) : observationAt z 19 = ⟨z.rip,4,some (z.regs.rsi + z.regs.r11,8),none⟩ := rfl
  have ob20 (z : Cpu) : observationAt z 20 = ⟨z.rip,3,none,none⟩ := rfl
  have ob21 (z : Cpu) : observationAt z 21 = ⟨z.rip,2,none,none⟩ := rfl
  have loc : Located b t xs := by
    simp [Located,offsets,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,tagged,buddyWord,cond,e.c161,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  have val : trace t xs = probe b s.regs.rdi q k := by
    simp [trace,ob17,ob18,ob19,ob20,ob21,probe,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,tagged,buddyWord,cond,e.c161,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  refine ⟨roll t xs,check e loc val ?_,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp [Safe,inside,probe]
    exact Or.inr (Or.inr ⟨_,slotTag e.valid hd,rfl⟩)
  all_goals simp [here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,tagged,buddyWord,cond,e.c161,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  all_goals first | exact h.held | exact h.intact | rfl

end Libp2p.HeapFree.X86_64
