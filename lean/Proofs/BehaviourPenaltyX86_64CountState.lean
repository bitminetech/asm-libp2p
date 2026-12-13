import Proofs.BehaviourPenaltyX86_64Conversion
import Proofs.BehaviourPenaltyX86_64Execution

namespace Libp2p.BehaviourPenalty.X86_64

open X86 X86.SoftFloat

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def precisionBits (count : Val) : BitVec 32 :=
  if (roundedCount count).2.inexact then 0x20 else 0

theorem reportPrecision (control : BitVec 32) (precision : Bool) :
    mxcsrRC (control ||| (if precision then 0x20#32 else 0#32)) = mxcsrRC control := by
  cases precision
  · simp only [Bool.false_eq_true, if_false, BitVec.or_zero]
  · unfold mxcsrRC
    have bits : ((control ||| 0x20#32) >>> (13 : Nat)) &&& 3#32 = (control >>> (13 : Nat)) &&& 3#32 := by
      rw [BitVec.ushiftRight_or_distrib]
      change (control >>> (13 : Nat) ||| 0#32) &&& 3#32 = _
      rw [BitVec.or_zero]
    simpa using congrArg BitVec.toNat bits

private theorem cvtProjection (s : Cpu) (control : mxcsrRC s.mxcsr = 0) :
    let cvt := i2f binary64 true 0 s.regs.rax
    let actual := convertCount s
    (actual.getXmm .x1).setWidth 64 = cvt.1 ∧
    actual.mxcsr = s.mxcsr ||| cvt.2 := by
  unfold convertCount
  rw [control]
  simp [Cpu.setXmm, Cpu.getXmm, Cpu.setRip, cvtsi2Low, Cpu.getReg, Regs.get]

private theorem doubleProjection (s : Cpu) (control : mxcsrRC s.mxcsr = 0) :
    let value := (s.getXmm .x1).setWidth 64
    let addition := faddsub binary64 0 false value value
    let actual := add s .x1 .x1
    (actual.getXmm .x1).setWidth 64 = addition.1 ∧
    actual.mxcsr = s.mxcsr ||| addition.2 := by
  unfold add
  rw [control]
  simp [Cpu.setXmm, Cpu.getXmm, Cpu.setRip, varithLow, varithCall, show (Size.q == Size.q) = true by decide]

private theorem highHalfFields (s : Cpu) :
    (highHalf s).regs.rax = (s.regs.rax >>> (1 : Nat)) ||| (s.regs.rax &&& 1#64) ∧
    (highHalf s).mxcsr = s.mxcsr := by
  have low (w : Val) : w &&& 1#64 &&& 0xffffffff#64 = w &&& 1#64 := by
    rw [BitVec.and_assoc]
    rfl
  simp [highHalf, jamLowBit, shiftHalf, keepLowBit, Cpu.setReg, Cpu.setRip, Cpu.undefBit,
    Cpu.setFlags, Regs.set, Value.writeView, Value.trunc, Size.mask, low]

theorem lowCountState (s : Cpu) (count : Val)
    (input : s.regs.rax = count) (mode : mxcsrRC s.mxcsr = 0) (small : count.msb = false) :
    let actual := converted s count
    (actual.getXmm .x1).setWidth 64 = (roundedCount count).1 ∧
      actual.mxcsr = s.mxcsr ||| precisionBits count := by
  have signClear : count.getLsbD 63 = false := small
  obtain ⟨bits, flags⟩ := cvtProjection s mode
  have val := signedConvert_value count signClear
  have flagsEq := signedConvert_flags count signClear
  rw [input] at bits flags
  simp only [converted, small, Bool.false_eq_true, if_false, Cpu.setRip]
  exact ⟨bits.trans val, flags.trans (congrArg (s.mxcsr ||| ·) flagsEq)⟩

theorem highCountState (s : Cpu) (count : Val)
    (input : s.regs.rax = count) (mode : mxcsrRC s.mxcsr = 0) (large : count.msb = true) :
    let actual := converted s count
    (actual.getXmm .x1).setWidth 64 = (roundedCount count).1 ∧
      actual.mxcsr = s.mxcsr ||| precisionBits count := by
  let t := highHalf s
  let jam := (count >>> (1 : Nat)) ||| (count &&& 1#64)
  obtain ⟨reg, mx⟩ := highHalfFields s
  have tReg : t.regs.rax = jam := by simpa only [input] using reg
  have tMode : mxcsrRC t.mxcsr = 0 := mx ▸ mode
  have top : count.getLsbD 63 = true := large
  have signClear : jam.getLsbD 63 = false := by
    have shape := countHighWord count top
    generalize h : countSignificand count.toNat = pair at shape
    cases pair
    exact shape.1
  have inputPrecision := signedConvert_flags jam signClear
  obtain ⟨bits, flags⟩ := cvtProjection t tMode
  rw [tReg] at bits flags
  have nextRounding : mxcsrRC (convertCount t).mxcsr = 0 := by
    rw [flags, inputPrecision, reportPrecision]
    exact tMode
  obtain ⟨finalBits, finalFlags⟩ := doubleProjection (convertCount t) nextRounding
  rw [bits] at finalBits finalFlags
  have model := unsignedHigh count top
  dsimp only at model
  simp only [converted, large, if_true]
  refine ⟨finalBits.trans model.1, ?_⟩
  rw [finalFlags, flags, mx, BitVec.or_assoc]
  exact congrArg (s.mxcsr ||| ·) model.2

end Libp2p.BehaviourPenalty.X86_64
