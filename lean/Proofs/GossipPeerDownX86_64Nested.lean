import Proofs.MeshRemoveX86_64Equal
import Proofs.GossipPeerDownX86_64Prepare
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000


variable {cell topic k : Word} {row : Row}

def nested (c : Call) := covers (c.frame-40) 40
def changed (c : Call) (x : Word) := nested c x ∨ c.a.changes x

theorem nestedStack (_ : Boundary rights c s) (x : Word) (hx : nested c x) : c.stackBytes x := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact ⟨j,by omega,rfl⟩

theorem changedOwned (e : Boundary rights c s) (x : Word) (hx : changed c x) : c.owned x :=
  Or.imp (nestedStack e x) id hx

theorem slotFrame (e : Boundary rights c s) (h : Stable (changed c) m n)
    (slots : Slots c s m cell topic k) : Slots c s n cell topic k := by
  have keep (x : Word) (slot : c.localWord x) (away : disjoint x 8 (c.frame-40) 40) :
      peek n x = peek m x := by
    apply MeshRemove.X86_64.kept (x:=x) h
    rintro b ⟨j,hj⟩ hb
    have here : covers x 8 b := ⟨j.val,j.isLt,hj⟩
    rcases hb with nested|⟨y,writable,byte⟩
    · exact away b here nested
    · exact (e.stackApart b (e.slot x slot b here)).1
        (e.geometry.withinState y (changeData writable) b byte)
  have retSafe : peek n c.stack = peek m c.stack := by
    apply MeshRemove.X86_64.kept (x:=c.stack) h
    rintro b ⟨j,hj⟩ hb
    exact e.returnApart _ (changedOwned e b hb) ⟨j.val,j.isLt,hj⟩
  have far (j : Nat) (bound : j+8 ≤ 56) :
      disjoint (c.frame+word j) 8 (c.frame-40) 40 := by
    rintro b ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
    unfold word at eq
    bv_omega
  refine ⟨retSafe.trans slots.link,(keep (c.frame+8) (.inl rfl) (far 8 (by decide))).trans slots.time,
    (keep (c.frame+16) (.inr (.inl rfl)) (far 16 (by decide))).trans slots.cfg,
    (keep (c.frame+24) (.inr (.inr (.inl rfl))) (far 24 (by decide))).trans slots.left,
    (keep (c.frame+32) (.inr (.inr (.inr (.inl rfl)))) (far 32 (by decide))).trans slots.cellAt,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl))))) (far 40 (by decide))).trans slots.topicAt⟩

theorem childStack (stk : t.regs.rsp = (c.frame-8)) :
    ∀ x, MeshRemove.X86_64.localBytes t x → nested c x := by
  rintro x ⟨j,hj⟩
  unfold MeshRemove.X86_64.frame at hj
  rw [stk] at hj
  refine ⟨j.val,by have := j.isLt; omega,?_⟩
  rw [hj];unfold word;bv_omega

theorem childEdits (occ : c.a.atRow cell topic row) (arg0 : ptr t = cell) (arg1 : arg t = topic) :
    ∀ x, MeshRemove.X86_64.edits t x → c.a.changes x := by
  intro x hx
  have f : MeshRemove.X86_64.ptr t = cell := arg0
  have g : MeshRemove.X86_64.arg t = topic := arg1
  unfold MeshRemove.X86_64.edits MeshRemove.X86_64.count MeshRemove.X86_64.failure at hx
  rw [f,g] at hx
  rcases hx with ⟨j,hj⟩|⟨j,hj⟩|⟨j,hj⟩
  · exact ⟨cell+40,Args.changing occ (by simp [rowWrite]),j.val,j.isLt,hj⟩
  · exact ⟨cell,Args.changing occ (by simp [rowWrite]),j.val,j.isLt,hj⟩
  · exact ⟨topic+288,Args.changing occ (by simp [rowWrite]),j.val,j.isLt,hj⟩

theorem childResult (e : Boundary rights c s) (occ : c.a.atRow cell topic row)
    (arg0 : ptr t = cell) (arg1 : arg t = topic) (stk : t.regs.rsp = (c.frame-8))
    (mem : u.mem = MeshRemove.X86_64.result (c.base+8896) t row.leave) :
    Stable (changed c) t.mem u.mem ∧
      agrees c.a (peek u.mem) (MeshRemove.update .x86_64 row.leave writeView cell topic (peek t.mem)) := by
  have stack := childStack stk
  have edits := childEdits occ arg0 arg1
  have spill := MeshRemove.X86_64.spilled (c.base+8896) t
  rw [mem]
  constructor
  · exact widen (MeshRemove.X86_64.full (MeshRemove.X86_64.phase3 (c.base+8896) t row.leave)) (fun x hx => Or.imp (stack x) (edits x) hx)
  · have data := keepData e (widen spill (fun x hx => nestedStack e x (stack x hx)))
    have f : MeshRemove.X86_64.ptr t = cell := arg0
    have g : MeshRemove.X86_64.arg t = topic := arg1
    unfold MeshRemove.X86_64.result
    rw [f,g]
    exact (writes e).apply occ .x86_64 data

theorem callStore (c : Call) (t : Cpu) :
    Stable (nested c) t.mem (poke t.mem (c.frame-8) (c.base+119)) := by
  unfold poke write
  refine PeerEvict.X86_64.Stable.word (unchanged t.mem (nested c)) (p:=c.frame-8) (v:=c.base+119) ?_
  rintro b ⟨j,hj,rfl⟩
  exact ⟨32+j,by omega,by unfold word; rw [BitVec.ofNat_add];bv_omega⟩

end Libp2p.GossipPeerDown.X86_64
