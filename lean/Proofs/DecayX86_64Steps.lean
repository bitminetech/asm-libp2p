import Requirements.DecayX86_64
import Proofs.DecayX86_64Numerics

namespace Libp2p.Decay.X86_64

open X86 X86.SoftFloat

theorem rounding_mode (s : Cpu) (h : fpEnvironment s) : mxcsrRC s.mxcsr = 0 := by
  have projected := congrArg (fun m : BitVec 32 => (m >>> (13 : Nat)) &&& 3) h
  simp only [BitVec.ushiftRight_and_distrib, BitVec.and_assoc] at projected
  exact congrArg BitVec.toNat projected

theorem mask_bits (s : Cpu) (h : fpEnvironment s) : (s.mxcsr >>> (7 : Nat)) &&& 63 = 63 := by
  have projected := congrArg (fun m : BitVec 32 => (m >>> (7 : Nat)) &&& 63) h
  simp only [BitVec.ushiftRight_and_distrib, BitVec.and_assoc] at projected
  exact projected

theorem simd_masked (s : Cpu) (fl : BitVec 32) (k : Cpu → Cpu)
    (h : (s.mxcsr >>> (7 : Nat)) &&& 63 = 63) :
    s.withSimd fl k = k {s with mxcsr := s.mxcsr ||| fl} := by
  have inactive : ~~~(s.mxcsr >>> (7 : Nat)) &&& 63 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    simp only [BitVec.getLsbD_and] at bit
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, bound]
    cases hi : (63#32).getLsbD i
    · simp
    · simp [hi] at bit
      simp [bit]
  have flagZero : fl &&& ~~~(s.mxcsr >>> (7 : Nat)) &&& 63#32 = 0#32 := by
    rw [BitVec.and_assoc]
    exact (congrArg (fun x => fl &&& x) inactive).trans BitVec.and_zero
  unfold Cpu.withSimd
  simp only [flagZero, bne_self_eq_false, Bool.false_eq_true, if_false]

def mulResult (s : Cpu) (p : Word × BitVec 32) : Cpu :=
  ({s with mxcsr := s.mxcsr ||| p.2}.setXmm .x1
    (((s.getXmm .x1 >>> (64 : Nat)) <<< (64 : Nat)) ||| (p.1.setWidth 64).setWidth 128)).setRip (s.rip + 4)

def mulEffect (s : Cpu) : Cpu :=
  let p := varithLow .mul .q (mxcsrRC s.mxcsr) (s.getXmm .x1) ((s.getXmm .x0).setWidth 64)
  ({s with mxcsr := s.mxcsr ||| p.2}.setXmm .x1 p.1).setRip (s.rip + 4)

def compareEffect (s : Cpu) : Cpu :=
  let a := (s.getXmm .x2).setWidth 64
  let b := (s.getXmm .x3).setWidth 64
  let fl := preFlags binary64 false a b
  ({s with mxcsr := s.mxcsr ||| fl}.setFlags (Flags.fcmpFlags (fcmp binary64 a b) s.flags)).setRip
    (s.rip + 4)

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setXmm .x1 ((counter s).setWidth 128)).setRip (s.rip + 4)
  | 1 => (s.setXmm .x0 ((factor s).setWidth 128)).setRip (s.rip + 4)
  | 2 => mulEffect s
  | 3 => (s.setXmm .x2 ((threshold s).setWidth 128)).setRip (s.rip + 4)
  | 4 => (s.setReg .q .rcx ((s.getXmm .x1).setWidth 64)).setRip (s.rip + 5)
  | 5 => (s.setReg .q .rax 0x7fffffffffffffff).setRip (s.rip + 10)
  | 6 =>
    let value := s.regs.rcx &&& s.regs.rax
    ((s.undefBit.2.setFlags (Flags.logic .q value s.undefBit.1 s.flags)).setReg .q .rcx value).setRip
      (s.rip + 3)
  | 7 => (s.setXmm .x3 (s.regs.rcx.setWidth 128)).setRip (s.rip + 5)
  | 8 => compareEffect s
  | 9 => s.setRip (if s.flags.cf || s.flags.zf then s.rip + 2 + 4 else s.rip + 2)
  | 10 => (s.setXmm .x1 0).setRip (s.rip + 4)
  | 11 => (s.writeMem .q s.regs.rdi ((s.getXmm .x1).setWidth 64)).setRip (s.rip + 4)
  | 12 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip
    (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 14) (s : Cpu) (running : s.ms = none)
    (floating : i.val = 2 ∨ i.val = 8 → (s.mxcsr >>> (7 : Nat)) &&& 63 = 63)
    (branching : i.val = 9 → X86.canonical (s.rip + 2 + 4) = true)
    (returning : i.val = 13 → X86.canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, counter,
      Ea.addr, Ea.offset, Regs.get, Cpu.readMem]
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, factor,
      Ea.addr, Ea.offset, Regs.get, Cpu.readMem]
  · simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ, step, Cpu.stopped, running,
      Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal, Op.anyLocked, Bool.false_and]
    exact simd_masked _ _ _ (floating (Or.inl rfl))
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, threshold,
      Ea.addr, Ea.offset, Regs.get, Cpu.readMem]
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running]
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  · have maskIdentity (x : BitVec 64) : x &&& Size.q.mask = x := by
      change x &&& BitVec.allOnes 64 = x
      apply BitVec.eq_of_getLsbD_eq
      intro j inside
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, decide_true, inside, Bool.and_true]
    simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Value.trunc, maskIdentity]
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Regs.get]
  · simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ, step, Cpu.stopped, running,
      Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal, Op.anyLocked, Bool.false_and]
    simp only [show (Size.q == Size.q) = true by decide, if_true]
    exact simd_masked _ _ _ (floating (Or.inr rfl))
  · have canonicalTarget : X86.canonical (s.rip + 2#64 + 4#64) = true := branching rfl
    by_cases cf : (s.flags.cf || s.flags.zf) = true <;>
      simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, Cc.eval,
        Cpu.setRipChecked, Cpu.setRip, cf, canonicalTarget, running]
  · have noFlags : vbinFlags .xorpd (s.getXmm .x1) (s.getXmm .x1) = 0 := rfl
    simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, noFlags, vbinApply]
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, Ea.addr, Ea.offset, Regs.get]
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, Size.bits]
  · simp [instructions, effect, step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked,
      Cpu.getReg, Regs.get, Cpu.readMem, Cpu.setReg, Cpu.setRip, returning rfl]

end Libp2p.Decay.X86_64
