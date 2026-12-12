import Reference.QEvent

namespace Libp2p.QClose

abbrev Word := BitVec 64

/-- Fixed fields from the pinned asm-quic CLOSE record in include/quic.inc. -/
def size : Nat := 32
def kind : Word := 7

structure Input where
  header : QRoom.Header
  connection : Word

structure CloseRecord where
  size : Word
  kind : Word
  connection : Word
  code : Word

structure Change where
  offset : Nat
  count : Nat
  record : CloseRecord

def Input.fits (input : Input) : Prop :=
  QRoom.headerBytes + input.header.count.toNat + size ≤ input.header.size.toNat

instance (input : Input) : Decidable input.fits := inferInstanceAs (Decidable (_ ≤ _))

def reference (input : Input) : Option Change :=
  if input.fits then
    some ⟨QRoom.headerBytes + input.header.count.toNat, input.header.count.toNat + size,
          ⟨BitVec.ofNat 64 size, kind, input.connection, 0⟩⟩
  else none

def status (input : Input) : Word := if input.fits then 0 else 1

def reservation (input : Input) : QEvent.Reservation :=
  ⟨input.header, ⟨kind, BitVec.ofNat 64 size⟩⟩

theorem reservation_layout (input : Input) (layout : QRoom.EventListCapacity input.header) :
    (reservation input).Layout :=
  ⟨layout, QEvent.Request.valid_of_producer (by
    change (QEvent.Request.mk 7 32).ProducerSize
    unfold QEvent.Request.ProducerSize
    exact ⟨rfl, rfl⟩)⟩

theorem reservation_fits (input : Input) (layout : QRoom.EventListCapacity input.header) :
    (reservation input).enough ↔ input.fits := by
  exact QEvent.Reservation.enough_iff (reservation_layout input layout)

theorem connection_fits (input : Input) (fits : input.fits) :
    QRoom.headerBytes + input.header.count.toNat + 16 + 8 ≤ input.header.size.toNat := by
  unfold Input.fits size at fits
  omega

theorem reservation_last (input : Input) :
    (reservation input).last = (reservation input).offset + 24 := rfl

end Libp2p.QClose
