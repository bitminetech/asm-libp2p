import Proofs.GossipPeerDownARM64Equal
import Proofs.PeerDownARM64Slots
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000


def early (c : Call) (x : Word) := c.stackBytes x ∨ c.a.child.changes x
theorem earlyOwned (x : Word) (h : early c x) : c.owned x :=
  Or.imp id Or.inl h

def nested (c : Call) := covers (c.frame-96) 96
def changed (c : Call) (x : Word) := nested c x ∨ c.a.child.changes x

theorem nestedStack (_ : Boundary c s) (x : Word) (hx : nested c x) : c.stackBytes x := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact ⟨j,by omega,rfl⟩

theorem changedOwned (e : Boundary c s) (x : Word) (hx : changed c x) : c.owned x :=
  Or.imp (nestedStack e x) Or.inl hx

theorem slotFrame (e : Boundary c s) (h : Stable (changed c) m n)
    (slots : Slots c s m) : Slots c s n := by
  have keep (x : Word) (slot : c.localWord x) (away : disjoint x 8 (c.frame-96) 96) :
      peek n x = peek m x := by
    apply MeshRemove.ARM64.kept (x:=x) h
    rintro b ⟨j,hj⟩ hb
    have here : covers x 8 b := ⟨j.val,j.isLt,hj⟩
    rcases hb with nested|⟨y,writable,byte⟩
    · exact away b here nested
    · exact (e.stackApart b (e.slot x slot b here)).1
        (e.geometry.gossip.withinState y (GossipPeerDown.changeData writable) b byte)
  have far (j : Nat) (bound : j+8 ≤ 96) :
      disjoint (c.frame+word j) 8 (c.frame-96) 96 := by
    rintro b ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
    unfold GossipPeerDown.word at eq
    bv_omega
  exact ⟨(keep (c.frame) (.inl rfl) (by simpa [word] using far 0 (by decide))).trans slots.fp,
    (keep (c.frame+8) (.inr (.inl rfl)) (far 8 (by decide))).trans slots.link,
    (keep (c.frame+16) (.inr (.inr (.inl rfl))) (far 16 (by decide))).trans slots.state,
    (keep (c.frame+24) (.inr (.inr (.inr (.inl rfl)))) (far 24 (by decide))).trans slots.request,
    (keep (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl))))) (far 32 (by decide))).trans slots.actions,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (far 40 (by decide))).trans slots.peer⟩

theorem childStack (_e : Boundary c s) (x : Word) (h : c.gossip.stackBytes x) :
    nested c x := by
  obtain ⟨j,hj,rfl⟩ := h
  refine ⟨j,by omega,?_⟩
  change c.frame-64-32 + word j = c.frame-96 + word j
  bv_omega

theorem resume (e : Boundary c s) (h : Entered c s t)
    (abi : ScoreMeshLeave.ARM64.ABI t u)
    (sameMem : GossipPeerDown.ARM64.Same c.gossip t u.mem) :
    At c s u (c.base+28) ∧ Stable (early c) s.mem u.mem ∧ Slots c s u.mem := by
  have inc : ∀ x, c.gossip.owned x → changed c x := fun x => Or.imp (childStack e x) id
  have stable : Stable c.gossip.owned t.mem u.mem :=
    ⟨sameMem.1,sameMem.2.1,by
      intro a n
      unfold Memory.canWrite
      induction n generalizing a with
      | zero => rfl
      | succ n ih => simp only [Memory.allPerm,sameMem.1,ih],sameMem.2.2⟩
  have child := widen stable inc
  have localMem : Stable c.stackBytes s.mem t.mem := h.memory.symm ▸ local5 e
  have d : Stable (early c) s.mem u.mem :=
    thenWrite (widen localMem (fun _ => Or.inl)) (widen child (fun x => Or.imp (nestedStack e x) id))
  have full := widen d earlyOwned
  obtain ⟨pc,sp,live,rest,regs,vec⟩ := abi
  exact ⟨⟨⟨live.trans h.held.live,full,rest.trans h.held.state,
    fun j hj a b => (regs j hj).trans (h.held.regs j hj a b),
    fun j a b => (vec j a b).trans (h.held.vectors j a b)⟩,
    pc.trans h.link,sp.trans h.stack⟩,d,slotFrame e child (initial e h)⟩

end Libp2p.PeerDown.ARM64
