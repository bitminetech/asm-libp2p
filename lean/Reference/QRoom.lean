import Reference.ShellRoom

namespace Libp2p.QRoom

abbrev Header := ShellRoom.Header

def headerBytes : Nat := 24

/-- The embedded asm-quic event list uses the fixed ByteList payload start,
and every occupied byte belongs to an aligned event. -/
def EventListCapacity (h : Header) : Prop :=
  h.offset.toNat = headerBytes ∧
  headerBytes + h.count.toNat ≤ h.size.toNat ∧ h.count.toNat % 8 = 0

abbrev reference : Header → BitVec 64 := ShellRoom.reference

/-- On initialized lists the saturated result agrees with the original
fixed-offset lookup, without underflow, and partitions the byte part. -/
def CapacityClaim : Prop :=
  ∀ h : Header, EventListCapacity h →
    reference h = h.size - BitVec.ofNat 64 headerBytes - h.count ∧
    (reference h).toNat = h.size.toNat - headerBytes - h.count.toNat ∧
    headerBytes + h.count.toNat + (reference h).toNat = h.size.toNat

end Libp2p.QRoom
