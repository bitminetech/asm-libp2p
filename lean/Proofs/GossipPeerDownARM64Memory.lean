import Models.GossipPeerDownARM64Entry
import Proofs.GossipPeerDownARM64Segments
import Proofs.MeshRemoveARM64Memory
import Proofs.GossipPeerDownView

namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩





theorem same (h : Stable c.owned s.mem m) : Same c s m :=
  ⟨h.1,h.2.1,h.2.2.2⟩

theorem loaded (e : Boundary c s) (h : Stable c.owned s.mem m) :
    HasImage c.base m := by
  exact image_transport e.code (fun j => h.2.2.2 _ fun hz =>
    (e.apart _ hz).1 ⟨j.val,j.isLt,rfl⟩)

theorem slotOwned (e : Boundary c s) (w : c.writable x) : ∀ b, covers x 8 b → c.owned b := by
  intro b hb
  rcases w with w|w
  · exact .inl (e.slot _ w _ hb)
  · exact .inr ⟨_,w,hb⟩

theorem storeStable (e : Boundary c s) (h : Stable c.owned s.mem m)
    (w : c.writable x) (v : Word) : Stable c.owned s.mem (poke m x v) := by
  apply h.word
  rintro b ⟨j,hj⟩; exact slotOwned e w b ⟨j.val,j.isLt,hj⟩

theorem loadStore (e : Boundary c s) (w : c.writable x)
    (k : c.readable y) (v : Word) :
    peek (poke m x v) y = writeView (peek m) x v y := by
  unfold writeView
  split
  · subst y; exact PeerEvict.ARM64.readWordWrite _ _ _
  · rename_i ne
    apply MeshRemove.ARM64.freshWord
    rintro a ⟨j,hj⟩ ⟨l,hl⟩
    exact e.isolated x w y k (Ne.symm ne) a ⟨j.val,j.isLt,hj⟩ ⟨l.val,l.isLt,hl⟩

theorem writes (e : Boundary c s) : Writes c.a peek poke :=
  ⟨fun _ _ _ hx _ hy => loadStore e (.inr hx) (.inr (.inl hy)) _⟩

theorem keepData (e : Boundary c s) (h : Stable c.stackBytes m n) :
    agrees c.a (peek n) (peek m) := by
  intro x hx
  apply MeshRemove.ARM64.kept h
  rintro b ⟨j,hj⟩ hs
  exact (e.stackApart b hs).1 (e.geometry.withinState x hx b ⟨j.val,j.isLt,hj⟩)

end Libp2p.GossipPeerDown.ARM64
