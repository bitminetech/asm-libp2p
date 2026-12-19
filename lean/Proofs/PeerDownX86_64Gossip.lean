import Proofs.GossipPeerDownX86_64Equal
import Proofs.PeerDownX86_64Slots
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000


def early (c : Call) (x : Word) := c.stackBytes x ∨ c.a.child.changes x
theorem earlyOwned (x : Word) (h : early c x) : c.owned x :=
  Or.imp id Or.inl h

def nested (c : Call) := covers (c.frame-104) 104
def changed (c : Call) (x : Word) := nested c x ∨ c.a.child.changes x

theorem nestedStack (_ : Boundary rights c s) (x : Word) (hx : nested c x) : c.stackBytes x := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact ⟨j,by omega,rfl⟩

theorem changedOwned (e : Boundary rights c s) (x : Word) (hx : changed c x) : c.owned x :=
  Or.imp (nestedStack e x) Or.inl hx

theorem slotFrame (e : Boundary rights c s) (h : Stable (changed c) m n)
    (slots : Slots c s m) : Slots c s n := by
  have keep (x : Word) (slot : c.localWord x) (away : disjoint x 8 (c.frame-104) 104) :
      peek n x = peek m x := by
    apply MeshRemove.X86_64.kept (x:=x) h
    rintro b ⟨j,hj⟩ hb
    have here : covers x 8 b := ⟨j.val,j.isLt,hj⟩
    rcases hb with nested|⟨y,writable,byte⟩
    · exact away b here nested
    · exact (e.stackApart b (e.slot x slot b here)).1
        (e.geometry.gossip.withinState y (GossipPeerDown.changeData writable) b byte)
  have retSafe : peek n c.stack = peek m c.stack := by
    apply MeshRemove.X86_64.kept (x:=c.stack) h
    rintro b ⟨j,hj⟩ hb
    exact e.returnApart _ (changedOwned e b hb) ⟨j.val,j.isLt,hj⟩
  have far (j : Nat) (bound : j+8 ≤ 88) :
      disjoint (c.frame+word j) 8 (c.frame-104) 104 := by
    rintro b ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
    unfold GossipPeerDown.word at eq
    bv_omega
  exact ⟨(keep (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (far 48 (by decide))).trans slots.state,
    (keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (far 56 (by decide))).trans slots.request,
    (keep (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (far 64 (by decide))).trans slots.actions,
    (keep (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (far 72 (by decide))).trans slots.peer,
    retSafe.trans slots.link⟩

theorem childStack (_e : Boundary rights c s) (x : Word) (h : c.gossip.stackBytes x) :
    nested c x := by
  obtain ⟨j,hj,rfl⟩ := h
  refine ⟨j,by omega,?_⟩
  change c.frame-8-56-40 + word j = c.frame-104 + word j
  bv_omega

theorem resume (e : Boundary rights c s) (h : Entered c s t)
    (abi : ScoreMeshLeave.X86_64.ABI t u)
    (sameMem : GossipPeerDown.X86_64.Same c.gossip t u.mem) :
    At c s u (c.base+36) ∧ Stable (early c) s.mem u.mem ∧ Slots c s u.mem := by
  have inc : ∀ x, c.gossip.owned x → changed c x := fun x => Or.imp (childStack e x) id
  have stable : Stable c.gossip.owned t.mem u.mem := sameMem
  have child := widen stable inc
  have localMem : Stable c.stackBytes s.mem t.mem := h.memory.symm ▸ local4 e
  have d : Stable (early c) s.mem u.mem :=
    thenWrite (widen localMem (fun _ => Or.inl)) (widen child (fun x => Or.imp (nestedStack e x) id))
  have full := widen d earlyOwned
  obtain ⟨pc,sp,live,regs⟩ := abi
  obtain ⟨sl,link⟩ := initial e h
  refine ⟨⟨⟨live,full,regs.trans h.held.saved⟩,pc.trans link,?_⟩,d,slotFrame e child sl⟩
  rw [sp,h.stack]; bv_omega

end Libp2p.PeerDown.X86_64
