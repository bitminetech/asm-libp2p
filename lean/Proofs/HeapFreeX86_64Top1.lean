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


theorem checkTop1 (e : Boundary r b s q) (h : Loop b s t q k 77)
    (fit : k.InHeap q) (cond : k.order = q.top) :
    ∃ u, Checked r b s q t (top b) u ∧ Loop b s u q k 161 ∧ u.mem = t.mem := by
  have im := loaded e h.intact
  have eq := isTop e.valid fit
  let xs : List (Fin 51) := [15, 16]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have here : t.rip = b+77#64 := h.pc
  have stepPC : word 77 = 77#64 := rfl
  have ob15 (z : Cpu) : observationAt z 15 = ⟨z.rip,3,none,none⟩ := rfl
  have ob16 (z : Cpu) : observationAt z 16 = ⟨z.rip,2,none,none⟩ := rfl
  have loc : Located b t xs := by
    simp [Located,offsets,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,eq,cond,e.c161,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  have val : trace t xs = top b := by
    simp [trace,ob15,ob16,top,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,eq,cond,e.c161,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  refine ⟨roll t xs,check e loc val ?_,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [Safe,inside,top]

  all_goals simp [here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,eq,cond,e.c161,h.live,h.stack,h.heap,h.pos,h.size,h.cap,h.list,h.tag]
  all_goals first | exact h.held | exact h.intact | rfl

end Libp2p.HeapFree.X86_64
