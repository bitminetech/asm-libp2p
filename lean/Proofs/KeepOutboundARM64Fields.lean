import Proofs.KeepOutboundARM64Body

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}
open ListOutbound.ARM64 (x2 x3 indexWord listCell peerNumber tableStart tableCount stateBytes tableField flagsAddress resultWord list_offset flags_offset)

theorem nodeField {k : Nat} (sp : k + 8 ≤ c.extent)
    (ha : Span (c.node + BitVec.ofNat 64 k) 8 a) : NodeByte c a := by
  obtain ⟨i,h,rfl⟩ := ha
  exact ⟨k+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem header (e : Entry c s) : 1344 ≤ c.extent := by
  have h := e.layout.offsetAfterHeader
  have f := e.layout.tableFits
  unfold PeerAt.stateHeaderSize at h
  omega

theorem flagSpan (e : Entry c s) {v : Peer} (peer : v.toNat < c.count)
    (ha : Span (c.flags v) 8 a) : NodeByte c a := by
  have fit := PeerAt.recordFits e.layout peer
  have ext : (v.setWidth 64).toNat = v.toNat := by simp; have := v.isLt; omega
  have loc : c.flags v = c.node + BitVec.ofNat 64
      (PeerAt.slotOffset c.start.toNat v.toNat + 72) := by
    rw [Context.flags,BitVec.ofNat_add,← ext,← PeerAt.scalarOffset]
    simp only [BitVec.add_assoc]
    rfl
  rw [loc] at ha
  apply nodeField _ ha
  unfold PeerAt.peerStride at fit
  omega

theorem linkOutside (call : Fin 3) (base : Address) (idx : ListOutbound.ARM64.Site) :
    atSite base (lookupSite call).val + 4 ≠ ListOutbound.ARM64.atSite (outboundBase base) idx := by
  unfold ListOutbound.ARM64.atSite outboundBase atSite
  have h : ∀ k : Fin 3, 4 * (lookupSite k).val ≤ 192 := by decide +kernel
  have lim := h call
  have lt := idx.isLt
  change idx.val < 11 at lt
  rw [BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ne_eq,BitVec.add_right_inj]
  have a : (BitVec.ofNat 64 (4 * (lookupSite call).val)).toNat ≤ 192 := by
    rw [BitVec.toNat_ofNat]; omega
  have b : (BitVec.ofNat 64 (4 * idx.val)).toNat ≤ 40 := by
    rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem separated (e : Entry c s) (a : Address) (h : Span (c.stackAt 13) 8 a) :
    ¬(Span c.array 262144 a ∨ Span (c.stackAt 12) 8 a ∨ Span c.node c.extent a ∨
        Span (outboundBase c.base) 44 a) := by
  have st := stackByte (by decide : 13 < 14) h
  rintro (array|index|node|code)
  · exact (e.arrayApart a array).1 st
  · obtain ⟨i,hi,rfl⟩ := h
    obtain ⟨j,hj,eq⟩ := index
    exact stackApart (c:=c) (by decide : 13 < 14) (by decide : 12 < 14) (by decide) ⟨i,hi⟩ ⟨j,hj⟩ eq
  · exact (e.nodeApart a node).1 st
  · exact e.stackApart a st (.inr code)

end Libp2p.KeepOutbound.ARM64
