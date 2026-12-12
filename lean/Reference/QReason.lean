namespace Libp2p.QReason

def handshakeTimeout : BitVec 64 := 4
def wrongPeer : BitVec 64 := 6
def resourceLimit : BitVec 64 := 8

/-- The reason attached to a libp2p dial-failure action. -/
def translate (quicReason : BitVec 64) : BitVec 64 :=
  if quicReason = handshakeTimeout then 1
  else if quicReason = wrongPeer then 3
  else if quicReason = resourceLimit then 4
  else 2

theorem select_eq (reason : BitVec 64) :
    (if reason = 4#64 then 1#64 else if reason = 8#64 then 4#64
      else if reason = 6#64 then 3#64 else 2#64) = translate reason := by
  by_cases timeout : reason = 4#64
  · simp [translate, handshakeTimeout, timeout]
  by_cases peer : reason = 6#64
  · simp [translate, handshakeTimeout, wrongPeer, peer]
  by_cases limit : reason = 8#64
  · simp [translate, handshakeTimeout, wrongPeer, resourceLimit, limit]
  · simp [translate, handshakeTimeout, wrongPeer, resourceLimit, timeout, peer, limit]

def equalBit (reason expected : BitVec 64) : BitVec 64 :=
  if (reason ^^^ expected) = 0 then 1 else 0

theorem arithmetic_eq (reason : BitVec 64) :
    equalBit reason 6 + (equalBit reason 8 <<< 1) - equalBit reason 4 + 2 = translate reason := by
  have eq_xor (expected : BitVec 64) : (reason ^^^ expected) = 0 ↔ reason = expected := by
    constructor
    · intro zero
      have equality := congrArg (· ^^^ expected) zero
      simpa [BitVec.xor_assoc] using equality
    · intro eq
      simp [eq]
  unfold equalBit
  simp only [eq_xor, ← select_eq]
  by_cases timeout : reason = 4#64
  · subst reason
    decide +kernel
  by_cases peer : reason = 6#64
  · subst reason
    decide +kernel
  by_cases limit : reason = 8#64
  · subst reason
    decide +kernel
  · simp [timeout, peer, limit] <;> decide +kernel

theorem boundary_vectors :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0x100000004, 0x100000006, 0x100000008,
      0x8000000000000000, 0xffffffffffffffff] : List (BitVec 64)).map translate =
    [2, 2, 2, 2, 1, 2, 3, 2, 4, 2, 2, 2, 2, 2, 2, 2] := by
  decide +kernel

end Libp2p.QReason
