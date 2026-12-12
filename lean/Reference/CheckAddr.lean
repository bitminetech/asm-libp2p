namespace Libp2p.CheckAddr

def addressBytes : Nat := 32
def familyOffset : Nat := 0
def portOffset : Nat := 8
def alignment : Nat := 8

def valid (family port : BitVec 64) : Prop :=
  (family = 4 ∨ family = 6) ∧ port.toNat < 65536

instance (family port : BitVec 64) : Decidable (valid family port) :=
  inferInstanceAs (Decidable ((_ ∨ _) ∧ _))

def status (family port : BitVec 64) : BitVec 64 :=
  if valid family port then 0#64 else 2#64

def badBits (family port : BitVec 64) : BitVec 64 :=
  ((family &&& 0xfffffffffffffffd#64) ^^^ 4#64) ||| (port >>> 16)

private theorem family_valid (family : BitVec 64) :
    family &&& 0xfffffffffffffffd#64 = 4#64 ↔ family = 4 ∨ family = 6 := by
  constructor
  · intro masked
    have classify (choice : BitVec 64) (choiceMasked : choice &&& 0xfffffffffffffffd#64 = 4#64)
        (choiceBit : family.getLsbD 1 = choice.getLsbD 1) : family = choice := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i inside
      by_cases atBit : i = 1
      · simpa only [atBit] using choiceBit
      · have same := congrArg (fun value : BitVec 64 => value.getLsbD i) (masked.trans choiceMasked.symm)
        have keep : (0xfffffffffffffffd#64 : BitVec 64).getLsbD i = true := by
          change (~~~(2#64)).getLsbD i = true
          rw [BitVec.getLsbD_not]
          have bitClear : (2#64).getLsbD i = false := by
            rw [BitVec.getLsbD_ofNat]
            have bit : (2 : Nat).testBit i = false := by
              have eq : 2 = 2^1 := rfl
              rw [eq, Nat.testBit_two_pow]
              simp [Ne.symm atBit]
            simp [bit]
          simp only [inside, bitClear, decide_true, Bool.not_false, Bool.true_and]
        simpa only [BitVec.getLsbD_and, keep, Bool.and_true] using same
    cases bit : family.getLsbD 1
    · exact .inl (classify 4 rfl bit)
    · exact .inr (classify 6 rfl bit)
  · rintro (rfl | rfl) <;> rfl

theorem badBits_zero (family port : BitVec 64) :
    badBits family port = 0#64 ↔ valid family port := by
  rw [badBits, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, family_valid]
  have portCheck : (port >>> (16 : Nat)) = 0#64 ↔ port.toNat < 65536 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change port.toNat / 65536 = 0 ↔ port.toNat < 65536
    exact Nat.div_eq_zero_iff_lt (by decide)
  rw [portCheck]
  rfl

theorem scalar_status (family port : BitVec 64) :
    (if badBits family port = 0#64 then 0#64 else 2#64) = status family port := by
  simp only [badBits_zero, status]

end Libp2p.CheckAddr
