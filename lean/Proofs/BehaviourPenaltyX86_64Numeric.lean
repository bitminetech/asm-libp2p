import Requirements.BehaviourPenaltyX86_64Equal
import Proofs.BehaviourPenaltyX86_64CountState
import Proofs.BehaviourPenaltyX86_64Add

namespace Libp2p.BehaviourPenalty.X86_64

open X86 X86.SoftFloat

set_option maxRecDepth 100000
set_option maxHeartbeats 1800000

private theorem flags_compose (count addition : Exceptions) (subnormal : Bool) :
    (if count.inexact then 0x20#32 else 0) |||
      ((if addition.invalid then fIE else 0) ||| x86RoundFlags addition |||
        (if subnormal then fDE else 0)) =
    stickyBits { addition with inexact := addition.inexact || count.inexact, denormalOperand := subnormal } := by
  unfold stickyBits x86RoundFlags
  cases count.inexact <;> cases addition.inexact <;> cases addition.invalid <;>
    cases addition.overflow <;> cases subnormal <;>
    simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, if_false, if_true] <;> decide +kernel

private theorem scalarAdd (s : Cpu) (mode : mxcsrRC s.mxcsr = 0) :
    let expected := faddsub binary64 0 false (counterWord s) ((s.getXmm .x1).setWidth 64)
    let actual := computed s
    (actual.getXmm .x0).setWidth 64 = expected.1 ∧ actual.mxcsr = s.mxcsr ||| expected.2 := by
  unfold computed add
  simp only [Cpu.getXmm, Cpu.setXmm, Cpu.setRip, mode, varithLow, varithCall,
    show (Size.q == Size.q) = true by decide]
  simp

theorem computed_reference (s : Cpu) (old : BitVec 32) (counter count : Val)
    (value : (s.getXmm .x1).setWidth 64 = (roundedCount count).1)
    (control : s.mxcsr = old ||| precisionBits count)
    (rounding : mxcsrRC old = 0) (buffer : counterWord s = counter) :
    let expected := update .x86_64 counter count
    ((computed s).getXmm .x0).setWidth 64 = expected.1 ∧
    (computed s).mxcsr = old ||| stickyBits expected.2 := by
  have mode : mxcsrRC s.mxcsr = 0 := by
    rw [control]
    exact (reportPrecision old (roundedCount count).2.inexact).trans rounding
  have curr := scalarAdd s mode
  dsimp only at curr ⊢
  have valid := count_finite count
  have addition := faddsub_count counter (roundedCount count).1 valid.1 valid.2.1 valid.2.2
  unfold AdditionCorrect at addition
  rw [value, buffer, addition] at curr
  refine ⟨curr.1, ?_⟩
  rw [curr.2, control, BitVec.or_assoc]
  exact congrArg (old ||| ·)
    (flags_compose (roundedCount count).2
      (addCount .x86_64 counter (roundedCount count).1).2 (isSubnormal counter))

theorem converted_reference (s : Cpu) (counter count : Val)
    (loaded : s.regs.rax = count) (mode : mxcsrRC s.mxcsr = 0)
    (buffer : counterWord (converted s count) = counter) :
    let expected := update .x86_64 counter count
    let actual := computed (converted s count)
    (actual.getXmm .x0).setWidth 64 = expected.1 ∧
    actual.mxcsr = s.mxcsr ||| stickyBits expected.2 := by
  cases high : count.msb
  · have state := lowCountState s count loaded mode high
    exact computed_reference _ _ _ _ state.1 state.2 mode buffer
  · have state := highCountState s count loaded mode high
    exact computed_reference _ _ _ _ state.1 state.2 mode buffer

end Libp2p.BehaviourPenalty.X86_64
