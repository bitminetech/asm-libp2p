import Proofs.ByteComparisonX86_64Schedule

namespace Libp2p.ByteComparison.X86_64

open X86
open VarintPut.X86_64 (Observation)

def fixedObserve (base job out stack : Val) (i : Site) : Observation :=
  let len := instructions[i.val]!.len
  match i.val with
  | 1 => ⟨sitePC base i, len, some (job + 32#64, 8), none⟩
  | 2 => ⟨sitePC base i, len, some (job + 40#64, 8), none⟩
  | 5 => ⟨sitePC base i, len, some (job, 8), none⟩
  | 6 => ⟨sitePC base i, len, some (job + 8#64, 8), none⟩
  | 10 => ⟨sitePC base i, len, some (job + 16#64, 8), none⟩
  | 11 => ⟨sitePC base i, len, some (job + 24#64, 8), none⟩
  | 16 => ⟨sitePC base i, len, none, some (out, 8)⟩
  | 20 => ⟨sitePC base i, len, none, some (stack - 8#64, 8)⟩
  | 22 => ⟨sitePC base i, len, some (stack, 8), none⟩
  | _ => ⟨sitePC base i, len, none, none⟩

def stackAfter (i : Site) (stack : Val) : Val :=
  if i = 0 ∨ i = 20 then stack - 8#64 else if i = 21 then stack + 8#64 else stack

def fixedLog (base job out : Val) : List Site → Val → List Observation
  | [], _ => []
  | i :: rest, stack =>
    fixedObserve base job out stack i :: fixedLog base job out rest (stackAfter i stack)

private theorem observation_fixed {base : Val} {s : Cpu} {i : Site} (pc : s.rip = sitePC base i) :
    observe s instructions[i.val]! = fixedObserve base s.regs.rdi s.regs.rcx s.regs.rsp i := by
  have all : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨
      i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨
      i.val = 20 ∨ i.val = 21 ∨ i.val = 22 := by omega
  rcases all with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals simp [observe, ByteEquality.X86_64.observe, instructions, fixedObserve, h, pc, Ea.addr, Ea.offset, Regs.get]

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem stack_step {base : Val} {s t : Cpu} {i : Site} (one : StepAt base i s t)
    (notRet : i ≠ 22) (canonicalCallee : canonical (callee base) = true) :
    t.regs.rsp = stackAfter i s.regs.rsp := by
  obtain ⟨pc, live, _, rfl⟩ := one
  have all : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨
      i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨
      i.val = 20 ∨ i.val = 21 ∨ i.val = 22 := by omega
  have zero : (i = 0) ↔ i.val = 0 := Fin.ext_iff
  have call : (i = 20) ↔ i.val = 20 := Fin.ext_iff
  have pop : (i = 21) ↔ i.val = 21 := Fin.ext_iff
  rcases all with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals first
    | have link : i = 20 := Fin.ext h
      subst i
      have target : canonical (s.rip + 5#64 + (-177#64)) = true := by
        rw [pc, call_target]; exact canonicalCallee
      have regs := (MplexHeader.X86_64.call_effect s live (-177#64) target).2.1
      exact congrArg Regs.rsp regs
    | exact False.elim (notRet (Fin.ext h))
    | simp only [stackAfter, zero, call, pop, h]
      simp [instructions, step, Cpu.stopped, live, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.setRipChecked, Regs.set, Cpu.writeMem, Cpu.readMem, Cpu.readOperand, Cpu.getReg,
        Ea.addr, Ea.offset, Flags.subResult, Flags.addResult, Value.trunc, Size.mask,
        Value.writeView, apply_ite, Cpu.halt]
  all_goals simp only [show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun v => BitVec.and_allOnes]; rfl

def LastReturn : List Site → Prop
  | [] => True
  | i :: rest => (i = 22 → rest = []) ∧ LastReturn rest

theorem Run.fixed {base : Val} {s t : Cpu} {sites}
    (run : Run base sites s t) (last : LastReturn sites)
    (canonicalCallee : canonical (callee base) = true) :
    wrapperLog sites s = fixedLog base s.regs.rdi s.regs.rcx sites s.regs.rsp := by
  induction run with
  | refl => rfl
  | @next i rest s u t raw _ ih =>
    rcases last with ⟨atEnd, lastRest⟩
    by_cases ends : i = 22
    · have restNil := atEnd ends
      subst rest
      have obs := observation_fixed raw.1
      obtain ⟨_, _, _, rfl⟩ := raw
      simp only [wrapperLog, fixedLog, obs]
    · have sp := stack_step raw ends canonicalCallee
      have saves := (stepSaves s raw.2.1 i)
      have obs := observation_fixed raw.1
      obtain ⟨_, _, _, rfl⟩ := raw
      simp only [wrapperLog, fixedLog, obs, ih lastRest, saves.2.2.2.2.2.2.1,
        saves.2.2.2.2.2.2.2, sp]

theorem fixedLog_length (base job out : Val) (sites : List Site) (stack : Val) :
    (fixedLog base job out sites stack).length = sites.length := by
  induction sites generalizing stack with
  | nil => rfl
  | cons i rest ih => simp only [fixedLog, List.length_cons, ih]

end Libp2p.ByteComparison.X86_64
