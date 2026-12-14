import Proofs.AppStreamARM64Call
import Proofs.AppStreamPublic

namespace Libp2p.AppStream.ARM64

open Arm64

variable [placement : Placement] [inner : Stream.ARM64.Placement]

set_option maxRecDepth 6000
set_option maxHeartbeats 650000

theorem invokedHeader {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {off : Nat} (fits : off + 8 ≤ extent) :
    Stream.ARM64.headerAt (invoke base s) (BitVec.ofNat 64 off) = wordAt s off :=
  ((prefixAgree s (appFrameApart e.stateFrame)).subspan fits).read64

theorem publicTrace {base : Val} {s t : State} {extent : Nat} {g : Geometry}
    (es : Entry base s extent g) (et : Entry base t extent g)
    (state : node s = node t) (arg : input s = input t) (out : output s = output t)
    (stack : s.sp = t.sp) (h : handle s = handle t)
    (record : ∀ off, off + 8 ≤ extent → off % 8 = 0 → wordAt s off = wordAt t off) :
    fullTrace base s g = fullTrace base t g := by
  have fp : frame s = frame t := by unfold frame Stream.ARM64.frame; rw [stack]
  have resultPtr : callOutput s = callOutput t := by rw [callOutput, callOutput, fp]
  have eq := (invocationHandle es).trans (h.trans (invocationHandle et).symm)
  have nested : Stream.ARM64.fullTrace (leaf base) (invoke base s) g =
      Stream.ARM64.fullTrace (leaf base) (invoke base t) g := by
    apply Stream.ARM64.public_trace _ _ _ _ ((invokeNode _ _).trans (state.trans (invokeNode _ _).symm))
      ((invokeInput _ _).trans (arg.trans (invokeInput _ _).symm))
      ((invokeOutput _ _).trans (resultPtr.trans (invokeOutput _ _).symm)) fp eq
    intro inRange
    obtain ⟨off, fits, aligned, word⟩ :=
      Slot.indexed_offset _ (Stream.valid_slot es.valid) _ inRange
    rw [← eq, word, invokedHeader es fits, invokedHeader et fits, record off fits aligned]
  obtain ⟨same, fields⟩ := sameChoice es.valid h record
  change live s g = live t g at same
  change live t g ≠ 0 → ∀ f, f % 8 = 0 → f + 8 ≤ Stream.stride →
    wordAt s (live t g + f) = wordAt t (live t g + f) at fields
  have path : suffixPath s g = suffixPath t g := by
    simp only [suffixPath, same]
    by_cases missing : live t g = 0
    · simp only [missing, if_true]
    · rw [fields missing kindField (by decide) (by decide), fields missing flagsField (by decide) (by decide)]
  simp only [fullTrace, prefixTrace, nested, suffixTrace, path, fp, resultPtr, out, same, state]

end Libp2p.AppStream.ARM64
