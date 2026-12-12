import Reference.QRoom

namespace Libp2p.QEvent

abbrev Word := BitVec 64

structure Request where
  kind : Word
  size : Word

/-- The allocator initializes only the common header and the terminal word.
Its caller supplies the remainder of the specified record before publication. -/
def Request.Valid (q : Request) : Prop :=
  1 ≤ q.kind.toNat ∧ q.kind.toNat ≤ 7 ∧
  24 ≤ q.size.toNat ∧ q.size.toNat % 8 = 0

/-- Event tags and fixed record extents in asm-quic's pinned include/quic.inc.
The DATAGRAM and STREAM_WRITE payloads have an aligned variable extent. -/
def Request.ProducerSize (q : Request) : Prop :=
  q.size.toNat % 8 = 0 ∧
  match q.kind.toNat with
  | 1 => 64 ≤ q.size.toNat
  | 2 => q.size.toNat = 120
  | 3 | 6 | 7 => q.size.toNat = 32
  | 4 => 32 ≤ q.size.toNat
  | 5 => q.size.toNat = 24
  | _ => False

theorem Request.valid_of_producer {q : Request} (producer : q.ProducerSize) : q.Valid := by
  rcases producer with ⟨aligned, extent⟩
  unfold Valid
  split at extent <;> simp_all <;> omega

structure Reservation where
  header : QRoom.Header
  request : Request

def Reservation.enough (r : Reservation) : Prop :=
  r.request.size.toNat ≤ r.header.size.toNat - QRoom.headerBytes - r.header.count.toNat

instance (r : Reservation) : Decidable r.enough := inferInstanceAs (Decidable (_ ≤ _))

def Reservation.offset (r : Reservation) : Nat := QRoom.headerBytes + r.header.count.toNat
def Reservation.newCount (r : Reservation) : Nat := r.header.count.toNat + r.request.size.toNat
def Reservation.last (r : Reservation) : Nat := r.offset + (r.request.size.toNat - 8)

structure Change where
  newCount : Nat
  offset : Nat
  size : Word
  kind : Word

def reference (r : Reservation) : Option Change :=
  if r.enough then some ⟨r.newCount, r.offset, r.request.size, r.request.kind⟩ else none

def status (r : Reservation) : Word :=
  if r.enough then 0 else 1

def Reservation.Layout (r : Reservation) : Prop :=
  QRoom.EventListCapacity r.header ∧ r.request.Valid

theorem Reservation.enough_iff {r : Reservation} (valid : r.Layout) :
    r.enough ↔ r.offset + r.request.size.toNat ≤ r.header.size.toNat := by
  obtain ⟨⟨_, fit, _⟩, _⟩ := valid
  unfold enough offset
  omega

theorem Reservation.bounds {r : Reservation} (valid : r.Layout) (fits : r.enough) :
    24 ≤ r.offset ∧ r.offset % 8 = 0 ∧ r.newCount % 8 = 0 ∧
    r.offset + 16 ≤ r.last ∧ r.last % 8 = 0 ∧ r.last + 8 ≤ r.header.size.toNat ∧
    r.offset + 8 ≤ r.header.size.toNat ∧ r.offset + 16 ≤ r.header.size.toNat := by
  have bound := r.enough_iff valid |>.mp fits
  obtain ⟨⟨_, _, usedAligned⟩, _, _, atLeast, aligned⟩ := valid
  unfold last newCount offset QRoom.headerBytes at *
  omega

theorem Reservation.room_toNat {q : Reservation} (valid : q.Layout) :
    (q.header.size - 24#64 - q.header.count).toNat =
      q.header.size.toNat - QRoom.headerBytes - q.header.count.toNat := by
  have fits := valid.1.2.1
  have fixed : (24#64).toNat = QRoom.headerBytes := rfl
  have headerFits : 24#64 ≤ q.header.size := by
    change (24#64).toNat ≤ q.header.size.toNat
    omega
  have usedFits : q.header.count ≤ q.header.size - 24#64 := by
    change q.header.count.toNat ≤ (q.header.size - 24#64).toNat
    rw [BitVec.toNat_sub_of_le headerFits, fixed]
    omega
  rw [BitVec.toNat_sub_of_le usedFits, BitVec.toNat_sub_of_le headerFits, fixed]

theorem Reservation.offset_word (q : Reservation) :
    BitVec.ofNat 64 q.offset = q.header.count + 24#64 := by
  unfold offset QRoom.headerBytes
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]

theorem Reservation.count_word (q : Reservation) :
    BitVec.ofNat 64 q.newCount = q.header.count + q.request.size := by
  unfold newCount
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem Reservation.last_word {q : Reservation} (valid : q.Layout) :
    BitVec.ofNat 64 q.last = BitVec.ofNat 64 q.offset + q.request.size - 8#64 := by
  have low := valid.2.2.2.1
  have h : 8#64 ≤ q.request.size := by change 8 ≤ q.request.size.toNat; omega
  have sub : BitVec.ofNat 64 (q.request.size.toNat - 8) = q.request.size - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le h, BitVec.toNat_ofNat]
    change (q.request.size.toNat - 8) % 2^64 = q.request.size.toNat - 8
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) q.request.size.isLt)
  unfold last
  rw [BitVec.ofNat_add, sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Libp2p.QEvent
