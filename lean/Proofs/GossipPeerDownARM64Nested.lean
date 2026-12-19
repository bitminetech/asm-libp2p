import Proofs.MeshRemoveARM64Equal
import Proofs.GossipPeerDownARM64Prepare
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
set_option maxHeartbeats 700000


variable {cell topic k : Word} {row : Row}

def nested (c : Call) := covers (c.frame-32) 32
def changed (c : Call) (x : Word) := nested c x ∨ c.a.changes x

theorem nestedStack (_ : Boundary c s) (x : Word) (hx : nested c x) : c.stackBytes x := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact ⟨j,by omega,rfl⟩

theorem changedOwned (e : Boundary c s) (x : Word) (hx : changed c x) : c.owned x :=
  Or.imp (nestedStack e x) id hx

theorem slotFrame (e : Boundary c s) (h : Stable (changed c) m n)
    (slots : Slots c s m cell topic k) : Slots c s n cell topic k := by
  have keep (x : Word) (slot : c.localWord x) (away : disjoint x 8 (c.frame-32) 32) :
      peek n x = peek m x := by
    apply MeshRemove.ARM64.kept (x:=x) h
    rintro b ⟨j,hj⟩ hb
    have here : covers x 8 b := ⟨j.val,j.isLt,hj⟩
    rcases hb with nested|⟨y,writable,byte⟩
    · exact away b here nested
    · exact (e.stackApart b (e.slot x slot b here)).1
        (e.geometry.withinState y (changeData writable) b byte)
  have far (j : Nat) (bound : j+8 ≤ 64) :
      disjoint (c.frame+word j) 8 (c.frame-32) 32 := by
    rintro b ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
    unfold word at eq
    bv_omega
  refine ⟨(keep (c.frame) (.inl rfl) (by simpa [word] using far 0 (by decide))).trans slots.fp,
    (keep (c.frame+8) (.inr (.inl rfl)) (far 8 (by decide))).trans slots.link,
    (keep (c.frame+24) (.inr (.inr (.inl rfl))) (far 24 (by decide))).trans slots.time,
    (keep (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (far 32 (by decide))).trans slots.cfg,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (far 40 (by decide))).trans slots.left,
    (keep (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (far 48 (by decide))).trans slots.cellAt,
    (keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) (far 56 (by decide))).trans slots.topicAt⟩

theorem childStack (stk : t.sp = c.frame) :
    ∀ x, MeshRemove.ARM64.localBytes t x → nested c x := by
  rintro x ⟨j,hj⟩
  unfold MeshRemove.ARM64.frame at hj
  rw [stk] at hj
  refine ⟨j.val,by have := j.isLt; omega,?_⟩
  exact hj

theorem childEdits (occ : c.a.atRow cell topic row) (arg0 : ptr t = cell) (arg1 : arg t = topic) :
    ∀ x, MeshRemove.ARM64.edits t x → c.a.changes x := by
  intro x hx
  have f : MeshRemove.ARM64.ptr t = cell := arg0
  have g : MeshRemove.ARM64.arg t = topic := arg1
  unfold MeshRemove.ARM64.edits MeshRemove.ARM64.count MeshRemove.ARM64.failure at hx
  rw [f,g] at hx
  rcases hx with ⟨j,hj⟩|⟨j,hj⟩|⟨j,hj⟩
  · exact ⟨cell+40,Args.changing occ (by simp [rowWrite]),j.val,j.isLt,hj⟩
  · exact ⟨cell,Args.changing occ (by simp [rowWrite]),j.val,j.isLt,hj⟩
  · exact ⟨topic+288,Args.changing occ (by simp [rowWrite]),j.val,j.isLt,hj⟩

theorem childResult (e : Boundary c s) (occ : c.a.atRow cell topic row)
    (arg0 : ptr t = cell) (arg1 : arg t = topic) (stk : t.sp = c.frame)
    (mem : u.mem = MeshRemove.ARM64.result t row.leave) :
    Stable (changed c) t.mem u.mem ∧
      agrees c.a (peek u.mem) (MeshRemove.update .arm64 row.leave writeView cell topic (peek t.mem)) := by
  have stack := childStack stk
  have edits := childEdits occ arg0 arg1
  have spill := MeshRemove.ARM64.spilled t
  rw [mem]
  constructor
  · exact widen (MeshRemove.ARM64.full (MeshRemove.ARM64.phase3 t row.leave)) (fun x hx => Or.imp (stack x) (edits x) hx)
  · have data := keepData e (widen spill (fun x hx => nestedStack e x (stack x hx)))
    have f : MeshRemove.ARM64.ptr t = cell := arg0
    have g : MeshRemove.ARM64.arg t = topic := arg1
    unfold MeshRemove.ARM64.result
    rw [f,g]
    exact (writes e).apply occ .arm64 data

end Libp2p.GossipPeerDown.ARM64
