namespace Libp2p.PartialFlags

abbrev Word := BitVec 64

def stateConfigOffset : Nat := 1216
def statePeerTableOffset : Nat := 1328
def statePeerCountOffset : Nat := 1336
def stateTopicCountOffset : Nat := 1352
def stateSubscriptionTableOffset : Nat := 1360
def peerRecordBytes : Nat := 184
def peerFlagsOffset : Nat := 72
def subscriptionRecordBytes : Nat := 64
def peerQueryOffset : Nat := 0
def topicQueryOffset : Nat := 8
def queryBytes : Nat := 16
def resultBytes : Nat := 8

def requests (subscription : Word) : Bool := subscription.getLsbD 3
def supports (subscription : Word) : Bool := subscription.getLsbD 4
def negotiated (peer : Word) : Bool := peer.getLsbD 6

def value (enabled capability subscription : Word) : Word :=
  if enabled ≠ 0 ∧ negotiated capability = true then
    BitVec.ofNat 64 ((if requests subscription then 1 else 0) +
      (if supports subscription then 2 else 0))
  else 0

def status : Word := 0

structure TablesFit (bytes peerOff peerCount topicCount subscriptionOff : Nat) : Prop where
  peerAligned : peerOff % 8 = 0
  subscriptionAligned : subscriptionOff % 8 = 0
  peers : peerOff + peerCount * peerRecordBytes ≤ bytes
  subscriptions : subscriptionOff + peerCount * topicCount * subscriptionRecordBytes ≤ bytes

theorem peer_read_fits {bytes peerOff peerCount topicCount subscriptionOff peer : Nat}
    (fit : TablesFit bytes peerOff peerCount topicCount subscriptionOff)
    (index : peer < peerCount) :
    peerOff + peer * peerRecordBytes + peerFlagsOffset + 8 ≤ bytes := by
  have bound := Nat.mul_le_mul_right peerRecordBytes (Nat.succ_le_of_lt index)
  rw [Nat.succ_mul] at bound
  unfold peerRecordBytes at bound
  have upper := fit.peers
  unfold peerRecordBytes at upper
  unfold peerRecordBytes peerFlagsOffset
  omega

theorem subscription_read_fits
    {bytes peerOff peerCount topicCount subscriptionOff peer topic : Nat}
    (fit : TablesFit bytes peerOff peerCount topicCount subscriptionOff)
    (peerIndex : peer < peerCount) (topicIndex : topic < topicCount) :
    subscriptionOff + (peer * topicCount + topic) * subscriptionRecordBytes + 8 ≤ bytes := by
  have peers := Nat.mul_le_mul_right topicCount (Nat.succ_le_of_lt peerIndex)
  rw [Nat.succ_mul] at peers
  have index : peer * topicCount + topic + 1 ≤ peerCount * topicCount := by omega
  have bound := Nat.mul_le_mul_right subscriptionRecordBytes index
  rw [Nat.add_mul] at bound
  have upper := fit.subscriptions
  unfold subscriptionRecordBytes at bound upper ⊢
  omega

end Libp2p.PartialFlags

namespace Libp2p.PartialFlags

def offset (base : Word) (displacement : Nat) : Word :=
  base + BitVec.ofNat 64 displacement

structure Input where
  state : Word
  query : Word
  output : Word
  read : Word → Word

def Input.enabled (i : Input) : Word := i.read (offset i.state stateConfigOffset)

def Input.peerTable (i : Input) : Word := i.read (offset i.state statePeerTableOffset)
def Input.peerCount (i : Input) : Word := i.read (offset i.state statePeerCountOffset)
def Input.topicCount (i : Input) : Word := i.read (offset i.state stateTopicCountOffset)
def Input.subscriptionTable (i : Input) : Word := i.read (offset i.state stateSubscriptionTableOffset)

def Input.peer (i : Input) : Word := i.read (offset i.query peerQueryOffset)
def Input.topic (i : Input) : Word := i.read (offset i.query topicQueryOffset)

def Input.capabilityAddress (i : Input) : Word :=
  offset i.state (i.peerTable.toNat + i.peer.toNat * peerRecordBytes + peerFlagsOffset)

def Input.subscriptionAddress (i : Input) : Word :=
  offset i.state (i.subscriptionTable.toNat +
    (i.peer.toNat * i.topicCount.toNat + i.topic.toNat) * subscriptionRecordBytes)

def Input.capability (i : Input) : Word := i.read i.capabilityAddress
def Input.subscription (i : Input) : Word := i.read i.subscriptionAddress

def Input.result (i : Input) : Word := value i.enabled i.capability i.subscription

structure Input.Geometry (i : Input) (bytes : Nat) : Prop where
  stateAligned : i.state.toNat % 8 = 0
  queryAligned : i.query.toNat % 8 = 0
  outputAligned : i.output.toNat % 8 = 0
  stateSpan : i.state.toNat + bytes ≤ 2^64
  querySpan : i.query.toNat + queryBytes ≤ 2^64
  outputSpan : i.output.toNat + resultBytes ≤ 2^64
  header : stateSubscriptionTableOffset + 8 ≤ bytes
  activePeer : i.enabled ≠ 0 → i.peer.toNat < i.peerCount.toNat
  activeTopic : i.enabled ≠ 0 → negotiated i.capability = true →
    i.topic.toNat < i.topicCount.toNat
  activeTables : i.enabled ≠ 0 → TablesFit bytes i.peerTable.toNat i.peerCount.toNat
    i.topicCount.toNat i.subscriptionTable.toNat

theorem capability_scalar (i : Input) :
    i.capabilityAddress = i.state + i.peerTable + i.peer * 184#64 + 72#64 := by
  simp [Input.capabilityAddress, offset, peerRecordBytes, peerFlagsOffset,
    BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]

theorem subscription_scalar (i : Input) :
    i.subscriptionAddress =
      i.state + i.subscriptionTable + (i.peer * i.topicCount + i.topic) * 64#64 := by
  simp [Input.subscriptionAddress, offset, subscriptionRecordBytes,
    BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]

theorem negotiated_mask (word : Word) : negotiated word = false ↔ word &&& 64#64 = 0 := by
  constructor
  · intro absent
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro index inside
    rw [BitVec.getLsbD_and]
    change (word.getLsbD index && (64#64).getLsbD index) = (0#64).getLsbD index
    rw [BitVec.getLsbD_zero]
    have mask : (64#64).getLsbD index = decide (index = 6) := by
      change (BitVec.ofNat 64 (2^6)).getLsbD index = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [eq_comm, inside]
    rw [mask]
    by_cases eq : index = 6
    · simp [eq, negotiated] at absent ⊢
      exact absent
    · simp [eq]
  · intro zero
    have bit := congrArg (fun w : Word => w.getLsbD 6) zero
    simp only [BitVec.getLsbD_and] at bit
    change (word.getLsbD 6 && true) = false at bit
    exact (Bool.and_true _).symm.trans bit

end Libp2p.PartialFlags

namespace Libp2p.PartialFlags

theorem subscription_mask (word : Word) :
    (word >>> (3 : Nat)) &&& 3#64 =
      BitVec.ofNat 64 ((if requests word then 1 else 0) + (if supports word then 2 else 0)) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro index inside
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases request : requests word <;> cases support : supports word
  all_goals
    have bit3 : word.getLsbD 3 = _ := request
    have bit4 : word.getLsbD 4 = _ := support
    by_cases first : index = 0
    · subst index
      rw [BitVec.getLsbD_eq_getElem (show 3 < 64 by decide)] at bit3
      simp [bit3]
    by_cases second : index = 1
    · subst index
      rw [BitVec.getLsbD_eq_getElem (show 4 < 64 by decide)] at bit4
      simp [bit4]
    have beyond : 2 ≤ index := by omega
    have clear (n : Nat) (small : n < 4) : (BitVec.ofNat 64 n).getLsbD index = false := by
      rw [BitVec.getLsbD_ofNat]
      have bound : n < 2^index := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (show 2 > 0 by decide) beyond)
      simp [inside, Nat.testBit_lt_two_pow bound]
    rw [show (3#64).getLsbD index = false from clear 3 (by decide)]
    simp [clear, show 0 < 4 by decide, show 1 < 4 by decide,
      show 2 < 4 by decide, show 3 < 4 by decide]

end Libp2p.PartialFlags
