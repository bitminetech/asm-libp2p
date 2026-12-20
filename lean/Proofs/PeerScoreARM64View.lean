import Proofs.ShuffleGeometry
import Proofs.PeerScoreGeometry
import Proofs.RandomBlockMaterial
import Models.PeerScoreARM64Entry
import Proofs.PeerScoreARM64Segments
import Proofs.PeerEvictARM64Memory

namespace Libp2p.PeerScore.ARM64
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
  · exact .inr (w ▸ hb)

theorem Same.writeAt (e : Boundary c s) (h : Same c s m)
    (w : c.writable x) (v : Word) : Same c s (poke m x v) := by
  have k := (PeerEvict.ARM64.Stable.refl c.owned m).word (p := x) (v := v)
    (fun y hy => slotOwned e w y ⟨hy.choose.val,hy.choose.isLt,hy.choose_spec⟩)
  exact Shuffle.Delta.trans h ⟨k.2.2.2,k.2.1,fun a n z => (k.2.2.1 a n).symm ▸ z⟩


theorem savedWord (e : Boundary c s) (m : Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) :
    (m.write64 x v).read64 y = m.read64 y := by
  have d := e.isolated _ w _ k ne
  have h := (PeerEvict.ARM64.Stable.refl (covers x 8) m).word (p := x) (v := v)
    (fun b hb => ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  exact RandomBlock.cell64 fun j => h.2.2.2 _ (d _ ⟨j.val,j.isLt,rfl⟩)

theorem Call.localAt (c : Call) (k : Nat) (h : k < 160) (a : k % 8 = 0) :
    c.localWord (c.frame+word k) := ⟨k,Nat.zero_le _,h,a,rfl⟩

theorem Boundary.free (e : Boundary c s) {a : Word} {k : Nat} (rd : c.a.readable a k)
    (b : Word) (hb : covers a k b) : ¬c.owned b := by
  have h := (e.geometry.spanRead rd).2 _ hb
  rintro (stack|out)
  · exact e.stackApart _ stack h
  rcases rd with ⟨i,sz,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨j,less,rfl⟩ := hb
    exact e.geometry.stateApart _ out ⟨i+j,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact e.geometry.timeApart _ out hb

theorem Same.wordAt (h : Same c s m) (e : Boundary c s) (rd : c.a.readable x 8) :
    m.read64 x = s.mem.read64 x :=
  RandomBlock.cell64 fun i => h.cells _ (e.free rd _ ⟨i.val,i.isLt,rfl⟩)

theorem Same.phaseAt (h : Same c s m) (e : Boundary c s) (rd : c.a.readable x 4) :
    m.read32 x = s.mem.read32 x :=
  PeerEvict.ARM64.agreeRead32 _ _ _ fun i hi => h.cells _ (e.free rd _ ⟨i,hi,rfl⟩)

theorem Same.canRead (h : Same c s m) (e : Boundary c s) (rd : c.a.readable x 8) :
    m.canRead x 8 = true := h.read _ _ (e.reads _ (.inr rd))

end Libp2p.PeerScore.ARM64
