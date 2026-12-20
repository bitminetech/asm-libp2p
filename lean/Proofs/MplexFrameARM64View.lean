import Proofs.ShuffleGeometry
import Proofs.MplexFrameBuffers
import Models.MplexFrameARM64Entry
import Proofs.MplexFrameARM64Segments
import Proofs.PeerEvictARM64Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Memory} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def view (m : Memory) := m

theorem readView (m : Memory) (x : Word) : peek m x = (view m).read64 x :=
  rfl

theorem writeView (m : Memory) (x v : Word) : view (poke m x v) = (view m).write64 x v :=
  rfl

theorem Same.refl (c : Call) (s : State) : Same c s s.mem :=
  Shuffle.Delta.refl _ _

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





theorem loaded (e : Boundary c s) (h : Same c s m) :
    HasImage c.base m := by
  exact image_transport e.code (fun j => h.cells _ fun hz =>
    (e.apart _ hz).1 ⟨j.val,j.isLt,rfl⟩)

theorem slotOwned (e : Boundary c s) (w : c.writable x) : ∀ b, covers x 8 b → c.owned b := by
  intro b hb
  rcases w with w|w
  · exact .inl (e.slot _ w _ hb)
  · exact .inr (Args.edit e.geometry w hb)

theorem Same.writeAt (e : Boundary c s) (h : Same c s m)
    (w : c.writable x) (v : Word) : Same c s (poke m x v) := by
  have k := (PeerEvict.ARM64.Stable.refl c.owned m).word (p := x) (v := v)
    (fun y hy => slotOwned e w y ⟨hy.choose.val,hy.choose.isLt,hy.choose_spec⟩)
  exact Shuffle.Delta.trans h ⟨k.2.2.2,k.2.1,fun a n z => (k.2.2.1 a n).symm ▸ z⟩

theorem localUntouched (e : Boundary c s) (m : Memory) (w : c.localWord x) (v : Word) :
    Untouched c.a (view m) (view (poke m x v)) := by
  rw [writeView]
  exact fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w _ hx) hy)

theorem localOther (e : Boundary c s) (m : Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : peek (poke m x v) y = peek m y := by
  rw [readView,readView,writeView]
  exact (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem localData (e : Boundary c s) (m : Memory) (x y v : Word)
    (w : ∀ b, covers x 8 b → c.a.writes b) (k : c.localWord y) : peek (poke m x v) y = peek m y := by
  rw [readView,readView,writeView]
  exact (keepStore _ _ (fun z hx hy =>
    e.stackApart z (e.slot _ k z hy) (Args.writesData (w z hx)))).whole

theorem localRead (m : Memory) (x v : Word) : peek (poke m x v) x = v := by
  rw [readView,writeView]
  exact RandomBlock.store_load _ _ _

end Libp2p.MplexFrame.ARM64
