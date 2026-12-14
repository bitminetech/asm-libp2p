import Proofs.MsIsARM64Bounds
import Proofs.ByteComparisonARM64Public

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline

theorem publicTrace {base : Address} {s t : State} (es : Entry base s) (et : Entry base t)
    (same : SamePublic s t) : trace base s = trace base t := by
  have words (i : Nat) : stackWord s i = stackWord t i := by
    simp only [stackWord, protectedStack, same.stack]
  have wrap (i : Site) : wrapperObserve base s i = wrapperObserve base t i := by
    unfold wrapperObserve
    split <;> (try simp only [words, same.recordBase, same.len, same.out])
  have wr : wrapperObserve base s = wrapperObserve base t := funext wrap
  by_cases small : (count s).toNat ≤ maximumComparedBytes
  · have smallT : (count t).toNat ≤ maximumComparedBytes := same.countWord ▸ small
    have publicInput : ByteComparison.ARM64.SamePublic (calleeInput base s) (calleeInput base t) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [descriptorAtCall es, descriptorAtCall et, same.headerWord small, same.countWord, same.heldWord small]
      · rw [rightLengthAtCall es, rightLengthAtCall et, same.countWord]
      · exact words 4
      · change leftBase s = leftBase t
        simp only [leftBase, same.recordBase]
      · exact same.right
      · exact same.out
      · change frameEnd s = frameEnd t
        simp only [frameEnd, same.stack]
    have middle := ByteComparison.ARM64.invocation_public_trace
      (compareEntry es small) (compareEntry et smallT) publicInput
    simp only [trace, if_pos small, if_pos smallT, wr, middle]
  · have smallT : ¬ (count t).toNat ≤ maximumComparedBytes := same.countWord ▸ small
    simp only [trace, if_neg small, if_neg smallT, wr]

end Libp2p.MsIs.ARM64
