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


theorem checkBegin1 (e : Boundary r b s q) (cond : q.offset = 0#64) :
    ∃ u, Checked r b s q s (beginFree b s.regs.rsi) u ∧ Ready b s u q 198 ∧
      u.mem = s.mem ∧ u.regs.rdi = s.regs.rdi ∧ u.regs.rdx = q.offset := by
  have im := e.codeImage
  have iz (x : Val) : Value.isZero .q x = decide (x = 0#64) := zeroTest x false s.flags
  have input := e.fields.1
  unfold read at input
  have same : Intact s q s.mem := fun _ _ => rfl
  let xs : List (Fin 51) := [0, 1, 2]
  have pcAdd (x y : Val) : b+x+y = b+(x+y) := BitVec.add_assoc ..
  have plus8 (a : Word) (i : Nat) : a + word i + 8#64 = a + word (i+8) := plus a i 8
  have plus16 (a : Word) (i : Nat) : a + word i + 16#64 = a + word (i+16) := plus a i 16
  have ob0 (z : Cpu) : observationAt z 0 = ⟨z.rip,3,some (z.regs.rsi,8),none⟩ := rfl
  have ob1 (z : Cpu) : observationAt z 1 = ⟨z.rip,3,none,none⟩ := rfl
  have ob2 (z : Cpu) : observationAt z 2 = ⟨z.rip,6,none,none⟩ := rfl
  have loc : Located b s xs := by
    simp [Located,offsets,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,e.entry,e.live,cond,e.c198,input,same,Kept,iz]
  have val : trace s xs = beginFree b s.regs.rsi := by
    simp [trace,ob0,ob1,ob2,beginFree,xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,e.entry,e.live,cond,e.c198,input,same,Kept,iz]
  refine ⟨roll s xs,check e loc val ?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simp [Safe,inside,beginFree]

  all_goals simp [xs,roll,effect,effectWith,store,load,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      pcAdd,cmp,Cpu.setRipChecked,zeroCompare,carry,different,zeroTest,
      plus,plus8,plus16,im,e.entry,e.live,cond,e.c198,input,same,Kept,iz]
  all_goals first | exact same | rfl

end Libp2p.HeapFree.X86_64
