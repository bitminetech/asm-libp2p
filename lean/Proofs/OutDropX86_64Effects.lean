import Proofs.OutDropX86_64Schedule

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

open VarintLength.X86_64 (ambient)

def kept (s : Cpu) := (s.oracle.bits, ambient s)

set_option maxHeartbeats 3200000 in
private theorem wrapperPreserves (s : Cpu) (live : s.ms = none) (i : Fin 29) :
    kept (step instructions[i.val]! s) = kept s := by
  obtain ⟨j, bound⟩ := i
  have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, sites, List.map_cons, List.map_nil,
      List.getElem!_cons_succ, List.getElem!_cons_zero]
    simp only [step, Cpu.stopped, Option.isSome, Op.lockIllegal, Op.anyLocked, Op.lockable, live,
      Bool.false_or, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, wellFormed2, Operand.isMem, Cpu.push, Cpu.setRipChecked,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.readMem, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset]
    try rfl
  all_goals simp [kept, ambient, apply_ite, Cpu.halt, live]

set_option maxHeartbeats 3200000 in
private theorem copyPreserves (s : Cpu) (live : s.ms = none) (i : Fin 54) :
    kept (step Copy.X86_64.instructions[i.val]! s) = kept s := by
  obtain ⟨j, bound⟩ := i
  have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 := by omega
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Copy.X86_64.instructions, sites, List.map_cons, List.map_nil,
      List.getElem!_cons_succ, List.getElem!_cons_zero]
    simp only [step, Cpu.stopped, Option.isSome, Op.lockIllegal, Op.anyLocked, Op.lockable, live,
      Bool.false_or, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, wellFormed2, Operand.isMem, Cpu.push, Cpu.setRipChecked,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.readMem, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset]
    try rfl
  all_goals simp [kept, ambient, apply_ite, Cpu.halt, live]

theorem keptRun {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base events s t) : kept t = kept s := by
  induction run with
  | done => rfl
  | next edge _ ih =>
    apply ih.trans
    cases edge with
    | wrapper i _ live _ => exact wrapperPreserves _ live i
    | copy i _ live _ => exact copyPreserves _ live i

theorem effectsClaim : EffectsClaim := by
  intro base s e
  obtain ⟨t, run, _, abi, outside⟩ := serial e
  have same := keptRun run
  exact ⟨t, run, abi, congrArg Prod.fst same, congrArg Prod.snd same, outside⟩

end Libp2p.OutDrop.X86_64
