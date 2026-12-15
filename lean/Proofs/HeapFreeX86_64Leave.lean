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


theorem checkLeave (e : Boundary r b s q) (h : Ready b s t q 198) :
    ∃ u, Checked r b s q t (leave b s.regs.rsp) u ∧ Preserved s u ∧
      u.regs.rax = 0#64 ∧ u.mem = t.mem := by
  have im := loaded e h.intact
  have addr : t.mem.readSize .q s.regs.rsp = ret s :=
    h.intact.read (fun _ a ow => (e.separate _ ow).2.2.1 a)
  have good := e.canonicalRet
  unfold ret at good addr
  have zero : Value.trunc .d 0#64 = 0#64 := by decide
  let xs : List (Fin 51) := [49, 50]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have here : t.rip = b+198#64 := h.pc
  have stepPC : word 198 = 198#64 := rfl
  have ob49 (z : Cpu) : observationAt z 49 = ⟨z.rip,5,none,none⟩ := rfl
  have ob50 (z : Cpu) : observationAt z 50 = ⟨z.rip,1,some (z.regs.rsp,8),none⟩ := rfl
  have loc : Located b t xs := by
    simp [Located,offsets,ret,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,good,addr,zero,h.live,h.stack]
  have val : trace t xs = leave b s.regs.rsp := by
    simp [trace,ob49,ob50,leave,here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,good,addr,zero,h.live,h.stack]
  refine ⟨roll t xs,check e loc val ?_,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · simp [Safe,inside,leave]

  all_goals simp [here,stepPC,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,good,addr,zero,h.live,h.stack]
  all_goals first | exact h.held | exact h.intact | rfl

end Libp2p.HeapFree.X86_64
