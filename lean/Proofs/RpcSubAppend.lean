import Proofs.PeerTopicReference
import Proofs.RpcSubNotification
namespace Libp2p.RpcSub
open Arm64
set_option maxHeartbeats 3000000
variable {a : Args} {q : Request} {f : Fields} {frame x : Word} {t m n : Memory}

theorem headerSize (g : Geometry a) : 24 ≤ a.q.capacity := by
  have h : 24 ≤ a.q.first := g.list.header
  have k : a.q.first+a.q.count ≤ a.q.capacity := g.list.within
  omega

theorem Untouched.store (h : Untouched a m t) (x v : Word) :
    Untouched a (m.write64 x v) (t.write64 x v) := by
  have byte {u w : Memory} (same : Untouched a u w) (p : Word) (b : Byte) :
      Untouched a (u.write8 p b) (w.write8 p b) := by
    intro y hy
    by_cases eq : y = p
    · simp [Memory.read8,Memory.write8,eq]
    · simpa [Memory.read8,Memory.write8,eq] using same y hy
  unfold Memory.write64
  repeat apply byte
  exact h


def appended (a : Args) (f : Fields) (m : Memory) :=
  PeerTopic.reference Memory.write8 Memory.write64 a.actions (notification a.q f) m

theorem Untouched.appending (h : Untouched a m t) (f : Fields) :
    Untouched a (appended a f m) (appended a f t) := by
  have fill {u w : Memory} (same : Untouched a u w) (q : PeerTopic.Request) (p : Word) (i k : Nat) :
      Untouched a (PeerTopic.fill q Memory.write8 p i u k) (PeerTopic.fill q Memory.write8 p i w k) := by
    induction k generalizing i u w with
    | zero => exact same
    | succ k ih =>
      rw [PeerTopic.fill,PeerTopic.fill]
      apply ih
      intro y hy
      by_cases eq : y = p+PeerTopic.displacement i
      · simp [Memory.read8,Memory.write8,eq]
      · simpa [Memory.read8,Memory.write8,eq] using same y hy
  unfold appended PeerTopic.reference
  split
  · apply fill
    unfold PeerTopic.header
    repeat apply Untouched.store
    exact h
  exact h

def Ready (a : Args) (m t : Memory) :=
  ∀ x, a.data x → ¬covers a.actions a.q.capacity x → t.read8 x = m.read8 x

theorem Untouched.ready (h : Untouched a m t) : Ready a m t := fun x hx _ => h x hx

theorem Ready.node (g : Geometry a) (h : Ready a m t) : Unchanged m t a.state a.extent := by
  have sep := g.separate
  simp only [Args.buffers,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at sep
  exact fun x hx => h x (Args.data_of (p:=a.state) (n:=a.extent) (by simp [Args.buffers]) hx)
    (sep.1.2.1 _ hx)

theorem notifyFields {ix : Nat} (g : Geometry a) (d : Inputs a m.read64 m.read8)
    (safe : Untouched a m t) (p : Payload a frame t f ix)
    (flag : t.read64 (frame+56) = f.subscribe) :
    PeerTopic.Inputs t.read64 a.actions (frame+176) (frame+48) (notification a.q f) ∧
    ∀ j < (notification a.q f).n, t.read8 (frame+208+word j) = (notification a.q f).payload j := by
  have first := headerSize g
  have mem : (a.actions,a.q.capacity) ∈ a.buffers := by simp [Args.buffers]
  refine ⟨⟨(safe.wordAt (Args.firstWord mem (by omega))).trans d.capacity,
    (safe.wordAt (Args.access (i:=8) mem (by omega))).trans d.first,
    (safe.wordAt (Args.access (i:=16) mem (by omega))).trans d.count,?_,p.peer.trans (handleEq f g).symm,?_⟩,?_⟩
  · simpa [notification,PeerTopic.Request.n,BitVec.add_assoc] using p.size
  · simpa [notification,BitVec.add_assoc] using flag
  intro j hj
  simp only [PeerTopic.Request.n,notification,List.length_map] at hj
  simpa [PeerTopic.Request.payload,notification,hj] using AtBytes.iff.mp p.name j hj

end Libp2p.RpcSub
