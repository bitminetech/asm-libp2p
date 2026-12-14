import Proofs.MsIsX86_64Bounds

namespace Libp2p.MsIs.X86_64

open X86

private theorem wrapperPublic {s t : Cpu} (same : SamePublic s t) (base : Val) (i : Nat) :
    wrapperObserve base s i = wrapperObserve base t i := by
  unfold wrapperObserve
  simp only [same.record, same.length, same.output, same.stack, job, callStack]

theorem publicTrace {base : Val} {s t : Cpu} (es : Entry base s) (et : Entry base t)
    (same : SamePublic s t) : trace base s = trace base t := by
  have wrapper : wrapperObserve base s = wrapperObserve base t :=
    funext (wrapperPublic same base)
  unfold trace
  dsimp only
  rw [wrapper, same.countEq]
  by_cases small : (count t).toNat ≤ maximumComparedBytes
  · have yes : (count s).toNat ≤ maximumComparedBytes := same.countEq.symm ▸ small
    have logic : ByteComparison.X86_64.SamePublic (calleeInput base s) (calleeInput base t) := by
      refine ⟨?_, ?_, ?_, ?_, same.input, same.output, ?_⟩
      · rw [callDescriptor, callDescriptor, same.countEq, same.header yes, same.held yes]
      · rw [callRightLength, callRightLength, same.countEq]
      · simp only [calleeInput, job, same.stack]
      · simp only [calleeInput, leftBase, same.record]
      · simp only [calleeInput, callStack, same.stack]
    simp only [if_pos small, ByteComparison.X86_64.trace_public
      (compareEntry es yes) (compareEntry et small) logic]
  · simp only [if_neg small]

end Libp2p.MsIs.X86_64
