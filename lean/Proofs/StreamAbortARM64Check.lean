import Proofs.StreamRemoteFinReference
import Proofs.StreamAbortARM64Memory
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.StreamAbort.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def Check (b : Word) (s : State) (q : Request) :=
  let u := roll b s (path q)
  Located b s (path q) ∧ trace b s (path q) = entry b s q ∧
  u.pc = b+176 ∧ u.status = .Running ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.sp = frame s ∧
  u.readReg64 .x29 = frame s ∧ u.readReg64 .lr = b+156 ∧ u.mem = pending s q ∧
  ambient u = ambient {s with sp := frame s} ∧ StreamReset.ARM64.Kept s u

theorem flag0 (a : Word) : ((a &&& 1#64) ≠ 0#64) ↔ a.getLsbD 0 = true := by
  have mask : a &&& 1#64 = if a.getLsbD 0 then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 0
    · subst i
      cases a.getLsbD 0 <;> decide
    · have no : (1#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (1 : Nat).testBit i = false
        have yes : (1 : Nat) = 2^0 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 0
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 0 <;> decide

theorem bit7 (q : Request) : (flags q)[7] = decide (flags q &&& 128#64 ≠ 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (StreamRemoteFin.flag7 _).symm

theorem bit0 (q : Request) : (flags q)[0] = decide (flags q &&& 1#64 ≠ 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (flag0 _).symm

end Libp2p.StreamAbort.ARM64
