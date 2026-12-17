import Proofs.StreamRemoteFinReference
import Proofs.MuxEndFrameARM64Memory
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.MuxEndFrame.ARM64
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
  u.pc = (if matched q then b-3984 else if finish q then b-71024 else b+76) ∧ u.status = .Running ∧ ptr u = (if finish q then slot (ptr s) q else ptr s) ∧
  arg u = (if finish q then actions s else arg s) ∧ actions u = (if finish q then arg s+160 else actions s) ∧ u.sp = frame s ∧
  u.readReg64 .x29 = frame s ∧ u.readReg64 .lr = (if matched q then b+76 else if finish q then b+68 else s.readReg64 .lr) ∧
  u.mem = pending s q ∧
  ambient u = ambient {s with sp := frame s} ∧ StreamReset.ARM64.Kept s u

theorem flag2 (a : Word) : ((a &&& 4#64) ≠ 0#64) ↔ a.getLsbD 2 = true := by
  have mask : a &&& 4#64 = if a.getLsbD 2 then 4#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 2
    · subst i
      cases a.getLsbD 2 <;> decide
    · have no : (4#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (4 : Nat).testBit i = false
        have yes : (4 : Nat) = 2^2 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 2
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 2 <;> decide

theorem flag3 (a : Word) : ((a &&& 8#64) ≠ 0#64) ↔ a.getLsbD 3 = true := by
  have mask : a &&& 8#64 = if a.getLsbD 3 then 8#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 3
    · subst i
      cases a.getLsbD 3 <;> decide
    · have no : (8#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (8 : Nat).testBit i = false
        have yes : (8 : Nat) = 2^3 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 3
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 3 <;> decide

end Libp2p.MuxEndFrame.ARM64
