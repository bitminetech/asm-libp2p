import Proofs.ConnTeardownIndex
import Requirements.ConnTeardown
import Proofs.StreamFreeReference
import Proofs.RandomBlockMaterial

namespace Libp2p.ConnTeardown

variable {a : Args} {p r x y : Word} {m n k i j : Nat}

theorem disjoint.flip (h : disjoint p m r n) : disjoint r n p m :=
  fun z b c => h z c b

theorem covers.slice (h : covers (p + word i) n x) (fit : i+n ≤ m) :
    covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨i+j, by omega, by rw [eq,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem covers.within (h : covers p n x) (fit : n ≤ m) : covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨j, by omega, eq⟩

theorem disjoint.left (h : disjoint p m r n) (fit : i+k ≤ m) :
    disjoint (p + word i) k r n :=
  fun z hz => h z (hz.slice fit)

theorem disjoint.right (h : disjoint p m r n) (fit : i+k ≤ n) :
    disjoint p m (r + word i) k := (h.flip.left fit).flip

theorem separateOffsets {i j : Nat} (p : Word)
    (left : i+m ≤ 2^64) (right : j+n ≤ 2^64) (apart : i+m ≤ j ∨ j+n ≤ i) :
    disjoint (p + word i) m (p + word j) n := by
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,word,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem Args.data_of (h : (p,n) ∈ a.buffers) (hx : covers p n x) : a.data x :=
  ⟨p,n,h,hx⟩


theorem Args.writesData (h : a.writes x) : a.data x := by
  rcases h with h|h
  · exact data_of (p:=a.state) (n:=a.extent) (by simp [buffers]) h
  · exact data_of (p:=a.actions) (n:=a.q.capacity) (by simp [buffers]) h

theorem Geometry.connFit (g : Geometry a) : conn a.q + 1680 ≤ a.extent := by
  have := g.within
  have layout := g.layout.tableFits
  unfold PeerOther.stride at layout
  unfold conn
  omega

theorem Geometry.peerFit (g : Geometry a) (bound : a.q.peer ≠ -1) :
    peerOffset a.q + 184 ≤ a.extent := by
  have := (g.peerLayout bound).2.2.1
  unfold Args.extent HeapFree.Request.extent
  omega

theorem Args.edit (g : Geometry a) (h : a.editWord p) (hx : covers p 8 x) : a.writes x := by
  cases h with
  | connField off _ fits => exact .inl ((hx.slice fits).slice g.connFit)
  | peerField bound off _ fits => exact .inl ((hx.slice fits).slice (g.peerFit bound))
  | actionField fits off body =>
    change 32 ≤ a.q.capacity - (reservation a.q).cursor at fits
    exact .inr ((hx.slice (m:=32) (by omega)).slice (by omega))

theorem Args.readable (g : Geometry a) (h : a.readWord p) (hx : covers p 8 x) : a.data x := by
  have state := @Args.data_of a a.state x a.extent (by simp [buffers])
  have input := @Args.data_of a a.input x 16 (by simp [buffers])
  have actions := @Args.data_of a a.actions x a.q.capacity (by simp [buffers])
  have header : 2008 ≤ a.q.connections := g.layout.headerFits
  have layout := g.connFit
  unfold conn at layout
  have cap : 24 ≤ a.q.capacity := by
    have offset : 24 ≤ a.q.offset := g.action.header
    have within : a.q.offset + a.q.used ≤ a.q.capacity := g.action.within
    omega
  cases h with
  | input => exact input (hx.within (by decide))
  | offset => exact input (hx.slice (i:=8) (by decide))
  | now => exact data_of (by simp [buffers]) hx
  | config off _ fits => exact state (hx.slice (by omega))
  | connField off _ fits => exact state ((hx.slice fits).slice g.connFit)
  | peerField bound off _ fits => exact state ((hx.slice fits).slice (g.peerFit bound))
  | alternateField hit off _ fits =>
    obtain ⟨hi,eq⟩ := otherRecord a.q hit
    have table := g.layout.tableFits
    unfold PeerOther.stride at table
    exact state ((hx.slice fits).slice (i:=alternate a.q) (by omega))
  | streamField r h off _ fits =>
    exact state ((hx.slice fits).slice (Nat.le_trans h.valid.free.slotFit (Nat.le_of_eq h.extent)))
  | rowField r h _ off _ fits =>
    exact state ((hx.slice fits).slice (Nat.le_trans h.valid.free.gossipFit (Nat.le_of_eq h.extent)))
  | start => exact actions (hx.slice (i:=8) (by omega))
  | used => exact actions (hx.slice (i:=16) (by omega))

end Libp2p.ConnTeardown
