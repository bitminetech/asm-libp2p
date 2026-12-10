import Proofs.YamuxHeaderX86_64Invocation
import Proofs.YamuxHeaderReference

namespace Libp2p.YamuxHeader.X86_64
open X86

theorem bswap_low_byte (v : BitVec 64) :
    (Value.bswap .d v).setWidth 8 = v.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem bswap_byte_8 (v : BitVec 64) :
    ((Value.bswap .d v) >>> 8).setWidth 8 = v.extractLsb' 16 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem bswap_byte_16 (v : BitVec 64) :
    ((Value.bswap .d v) >>> 16).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem bswap_byte_24 (v : BitVec 64) :
    ((Value.bswap .d v) >>> 24).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem rotate_byte_0 (v : BitVec 64) (cf : Bool) :
    ((Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8)) >>> 0).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem rotate_byte_8 (v : BitVec 64) (cf : Bool) :
    ((Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8)) >>> 8).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem actual_bswap_low_byte (v : BitVec 64) :
    (Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))).setWidth 8 = v.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_bswap_byte_8 (v : BitVec 64) :
    ((Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))) >>> 8).setWidth 8 = v.extractLsb' 16 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_bswap_byte_16 (v : BitVec 64) :
    ((Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))) >>> 16).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_bswap_byte_24 (v : BitVec 64) :
    ((Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))) >>> 24).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_rotate_byte_0 (v : BitVec 64) (cf : Bool) :
    ((Value.trunc .w (Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8))) >>> 0).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem actual_rotate_byte_8 (v : BitVec 64) (cf : Bool) :
    ((Value.trunc .w (Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8))) >>> 8).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem stored_bswap_low_byte (v : BitVec 64) :
    (Value.trunc .d (Value.bswap .d (Value.trunc .d v))).setWidth 8 = v.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem stored_bswap_byte_8 (v : BitVec 64) :
    ((Value.trunc .d (Value.bswap .d (Value.trunc .d v))) >>> 8).setWidth 8 = v.extractLsb' 16 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem stored_bswap_byte_16 (v : BitVec 64) :
    ((Value.trunc .d (Value.bswap .d (Value.trunc .d v))) >>> 16).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem stored_bswap_byte_24 (v : BitVec 64) :
    ((Value.trunc .d (Value.bswap .d (Value.trunc .d v))) >>> 24).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem stored_rotate_byte_0 (v : BitVec 64) (cf : Bool) :
    ((Value.trunc .w (Flags.rotResult .rol .w (Value.trunc .w v) cf 8)) >>> 0).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem stored_rotate_byte_8 (v : BitVec 64) (cf : Bool) :
    ((Value.trunc .w (Flags.rotResult .rol .w (Value.trunc .w v) cf 8)) >>> 8).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]

def writeBytes (m : Mem) (p : BitVec 64) : List (BitVec 8) → Mem
  | [] => m
  | b :: rest => writeBytes (m.write p b) (p + 1) rest

def expectedBytes (pre : Cpu) : List (BitVec 8) :=
  [0, pre.regs.r9.extractLsb' 0 8, pre.regs.r10.extractLsb' 8 8,
   pre.regs.r10.extractLsb' 0 8, pre.regs.r11.extractLsb' 24 8,
   pre.regs.r11.extractLsb' 16 8, pre.regs.r11.extractLsb' 8 8,
   pre.regs.r11.extractLsb' 0 8, pre.regs.rcx.extractLsb' 24 8,
   pre.regs.rcx.extractLsb' 16 8, pre.regs.rcx.extractLsb' 8 8,
   pre.regs.rcx.extractLsb' 0 8]

theorem type_byte (v : BitVec 64) :
    (Value.trunc .b v).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.trunc, Size.mask]

theorem actual_rotate_first (v : BitVec 64) (cf : Bool) :
    (Value.trunc .w (Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8))).setWidth 8 =
      v.extractLsb' 8 8 := by
  simpa using actual_rotate_byte_0 v cf

theorem outputMemory_expected (s : Cpu) :
    let pre := loadInputs s
    outputMemory s = writeBytes pre.mem pre.regs.r8 (expectedBytes pre) := by
  simp only [outputMemory, expectedBytes, writeBytes, Mem.writeSize, Mem.writeN, Size.bytes,
    flagWord, idWord, lengthWord, BitVec.add_assoc,
    ← BitVec.shiftRight_add, actual_rotate_first, actual_rotate_byte_8, actual_bswap_low_byte,
    actual_bswap_byte_8, type_byte]
  simp [stored_bswap_byte_16, stored_bswap_byte_24]

theorem expectedBytes_eq_reference (s : Cpu) :
    expectedBytes s = (fromWords (UInt64.ofBitVec (s.regs.r9))
      (UInt64.ofBitVec (s.regs.r10))
      (UInt64.ofBitVec (s.regs.r11))
      (UInt64.ofBitVec (s.regs.rcx))).map UInt8.toBitVec := by
  unfold fromWords
  rw [header_bitvec]
  simp [expectedBytes, Bytes.encode, Bytes.byteAt_eq_extract, UInt64.toNat_ofBitVec,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, UInt8.ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  all_goals omega


/-- The symbolic x86 stores write the pinned EthLib adapter bytes. -/
theorem outputMemory_refines (s : Cpu) (running : s.ms = none) :
    outputMemory s = writeBytes s.mem s.regs.r8
      ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec) := by
  obtain ⟨regs, _, memory, _⟩ := loadInputs_effect s running
  rw [outputMemory_expected, expectedBytes_eq_reference, memory, regs]

/-- The candidate decoded x86 call returns zero and writes the EthLib bytes.
Instruction fetch and section 8's complete baseline remain separate obligations. -/
theorem invocation_refines (s : Cpu) (running : s.ms = none)
    (target : canonical ((outputMemory s).readSize .q s.regs.rsp) = true) :
    let t := executeCall s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = (outputMemory s).readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = writeBytes s.mem s.regs.r8
      ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec) := by
  obtain ⟨rax, rsp, rip, mem, status⟩ := executeCall_effect s running target
  exact ⟨rax, rsp, rip, status, mem.trans (outputMemory_refines s running)⟩

/-- Writes change no byte outside their contiguous output extent. -/
theorem writeBytes_outside (m : Mem) (p a : BitVec 64) (bytes : List (BitVec 8))
    (outside : ∀ i, i < bytes.length → a ≠ p + BitVec.ofNat 64 i) :
    (writeBytes m p bytes).read a = m.read a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    have head : a ≠ p := by simpa using outside 0 (by simp)
    have tail (i : Nat) (valid : i < rest.length) : a ≠ p + 1 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact outside (1 + i) (by simp; omega)
    rw [writeBytes, ih (m.write p b) (p + 1) tail]
    exact Mem.read_write_ne m p a b head

theorem outputMemory_outside (s : Cpu) (running : s.ms = none) (a : BitVec 64)
    (outside : ∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) :
    (outputMemory s).read a = s.mem.read a := by
  obtain ⟨regs, _, memory, _⟩ := loadInputs_effect s running
  rw [outputMemory_expected]
  apply Eq.trans (writeBytes_outside _ _ _ _ ?_)
  · rw [memory]
  · simpa [expectedBytes, regs] using outside

/-- Separation from the return-address slot preserves the caller's target. -/
theorem outputMemory_return_address (s : Cpu) (running : s.ms = none)
    (apart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j) :
    (outputMemory s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  unfold Mem.readSize
  apply Mem.readN_congr
  intro i hi
  apply outputMemory_outside s running
  intro j hj
  exact apart i (by simpa [Size.bytes] using hi) j hj

theorem invocation_refines_disjoint (s : Cpu) (running : s.ms = none)
    (apart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let t := executeCall s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = writeBytes s.mem s.regs.r8
      ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec) := by
  have same := outputMemory_return_address s running apart
  have valid : canonical ((outputMemory s).readSize .q s.regs.rsp) = true := by rw [same]; exact target
  have result := invocation_refines s running valid
  simpa [same] using result

end Libp2p.YamuxHeader.X86_64
