import Proofs.YamuxHeaderARM64
import Proofs.YamuxHeaderReference

namespace Libp2p.YamuxHeader.ARM64

open Arm64

/-- All 64-bit words, including undefined type bytes, use the adapter's bytes. -/
theorem expectedBytes_eq_reference (s : State) :
    expectedBytes s = (fromWords (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
      (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x1)))
      (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x2)))
      (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x3)))).map UInt8.toBitVec := by
  unfold fromWords
  rw [header_bitvec]
  simp [expectedBytes, Bytes.encode, Bytes.byteAt_eq_extract, UInt64.toNat_ofBitVec,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, UInt8.ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  all_goals omega

/-- The decoded call writes the reference bytes and returns zero to the link register.
This is an evaluator refinement, not yet a fetched-execution or baseline proof. -/
theorem executeCall_refines (base : BitVec 64) (s : State)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    let t := executeCall base s
    t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.mem = s.mem.writeBytes (s.readReg64 .x4)
      ((fromWords (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
        (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x1)))
        (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x2)))
        (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x3)))).map UInt8.toBitVec) := by
  obtain ⟨zero, pc, sp, status, memory⟩ := executeCall_effect base s r0 r1 r2 r3 h0 h1 h2 h4 h8
  exact ⟨zero, pc, sp, status, memory.trans ((outputMemory_eq s).trans (by rw [expectedBytes_eq_reference]))⟩

end Libp2p.YamuxHeader.ARM64
