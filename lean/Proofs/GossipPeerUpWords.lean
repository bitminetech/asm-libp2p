import Requirements.GossipPeerUp
import Models.Zero

namespace Libp2p.GossipPeerUp

variable {q : Request}

def zeroJob (q : Request) : Zero.WordJob := ⟨word (bytes q),0,word (bytes q)⟩

theorem jobFits (q : Request) : Zero.Fits (job q) := by
  simp [Zero.Fits,job]

theorem bytesLimit (v : Valid q) : (word (bytes q)).toNat = bytes q := by
  have h := v.rings.slotsBound
  unfold DwRing.maxSlots at h
  simp only [word,bytes,DwRing.recordSize,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem zeroGood (q : Request) : Zero.valid (zeroJob q) = true := by
  simp [Zero.valid,zeroJob]

theorem alignedSize (q : Request) : bytes q / 8 * 8 = bytes q := by
  unfold bytes DwRing.recordSize
  omega

theorem encodeRing (q : Request) :
    word (DwRing.ringOffset (word q.rings).toNat (word q.width).toNat (word q.index).toNat) =
      ring q := by
  simp only [ring,DwRing.ringOffset,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem indexBase (v : Valid q) :
    (word q.stream.table.streams.offset).toNat = q.stream.table.streams.offset := by
  have h := v.stream.table.table.2.2.2.2
  change q.stream.table.streams.offset + AllocSlot.extent q.stream.table.streams < 2^64 at h
  simp only [word,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem correct (v : Valid q) (c : StreamOpen.Correct q.stream) : Correct q := by
  refine ⟨jobFits q,DwRing.ringFits v.rings v.peer,c,?_⟩
  intro h
  have e : opened q = StreamOpen.slot q.stream := (c.2.2.2.1 h).1
  unfold indexOf
  rw [e]
  rfl

end Libp2p.GossipPeerUp
