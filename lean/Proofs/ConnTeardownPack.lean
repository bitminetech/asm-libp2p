import Models.ConnTeardownStreamData
import Proofs.ConnTeardownParcel
import Proofs.ConnTeardownStream

namespace Libp2p.ConnTeardown

variable {a : Args} {r : StreamKill.Request} {f : Word} {m n : Arm64.Memory}

def positioned (_a : Args) (r : StreamKill.Request) :=
  (updateWord
    (updateWord emptyWords 88 (StreamFree.index r.free)) 64 (StreamKill.slot r))

def described (a : Args) (r : StreamKill.Request) :=
  (updateWord
    (updateWord (updateWord
    (updateWord (updateWord
    (updateWord (updateWord
    (updateWord (updateWord
    (updateWord (positioned a r) 72 (r.free.rpc.offset)) 80 (r.free.proposals.offset)) 96 (word (conn a.q))) 104 ((word (conn a.q)+1520))) 176 (r.free.live)) 184 (r.free.cursor)) 192 (r.free.current)) 128 (r.reset.flags)) 136 (r.free.tail)) 144 (r.free.bytes))

def stamped (a : Args) (r : StreamKill.Request) :=
  (updateWord
    (updateWord (updateWord
    (updateWord (updateWord (described a r) 224 (r.handle)) 152 (r.free.generation)) 232 (7)) 168 ((-1))) 160 (r.free.next))

def linked (a : Args) (r : StreamKill.Request) :=
  (updateWord (stamped a r) 112 (word (StreamFree.right r.free)))

def rooted (a : Args) (r : StreamKill.Request) :=
  (updateWord (linked a r) 120 (word (StreamFree.gossip r.free)))

def populated (a : Args) (r : StreamKill.Request) :=
  (updateWord
    (updateWord (updateWord (rooted a r) 200 (r.free.outbound)) 208 (r.free.inbound)) 216 (r.free.flags))

def primed (a : Args) (r : StreamKill.Request) := updateWord (stamped a r) 112 0


def envelope (a : Args) (r : StreamKill.Request) :=
  if word (StreamFree.gossip r.free) = 0 then rooted a r else populated a r

theorem streamInput (hr : Member a.q r)
    (h : StreamData a r n.read64) (d : StreamRest a r n.read64)
    (tr : Tracked a f m n (envelope a r)) :
    StreamKill.Inputs n.read64 a.state (f+64) a.actions r := by
  have w88 := tr.read 88 (StreamFree.index r.free) (by unfold envelope; split <;> rfl)
  have w64 := tr.read 64 (StreamKill.slot r) (by unfold envelope; split <;> rfl)
  have w72 := tr.read 72 (r.free.rpc.offset) (by unfold envelope; split <;> rfl)
  have w80 := tr.read 80 (r.free.proposals.offset) (by unfold envelope; split <;> rfl)
  have w96 := tr.read 96 (word (conn a.q)) (by unfold envelope; split <;> rfl)
  have w104 := tr.read 104 ((word (conn a.q)+1520)) (by unfold envelope; split <;> rfl)
  have w176 := tr.read 176 (r.free.live) (by unfold envelope; split <;> rfl)
  have w184 := tr.read 184 (r.free.cursor) (by unfold envelope; split <;> rfl)
  have w192 := tr.read 192 (r.free.current) (by unfold envelope; split <;> rfl)
  have w128 := tr.read 128 (r.reset.flags) (by unfold envelope; split <;> rfl)
  have w136 := tr.read 136 (r.free.tail) (by unfold envelope; split <;> rfl)
  have w144 := tr.read 144 (r.free.bytes) (by unfold envelope; split <;> rfl)
  have w224 := tr.read 224 (r.handle) (by unfold envelope; split <;> rfl)
  have w152 := tr.read 152 (r.free.generation) (by unfold envelope; split <;> rfl)
  have w232 := tr.read 232 (7) (by unfold envelope; split <;> rfl)
  have w168 := tr.read 168 ((-1)) (by unfold envelope; split <;> rfl)
  have w160 := tr.read 160 (r.free.next) (by unfold envelope; split <;> rfl)
  have w112 := tr.read 112 (word (StreamFree.right r.free)) (by unfold envelope; split <;> rfl)
  have w120 := tr.read 120 (word (StreamFree.gossip r.free)) (by unfold envelope; split <;> rfl)

  have pe : n.read64 (a.state+1328) = word r.free.peers := by rw [hr.peers]; exact h.peers
  have lk : n.read64 (a.state + word (StreamFree.left r.free)) = StreamFree.index r.free := by
    rw [← hr.predecessor,← BitVec.add_assoc]
    exact h.first
  have live := h.live
  have cursor := h.cursor
  have current := h.current
  have owner := hr.ownerOffset
  have predecessor : word (conn a.q) + 1520 = StreamFree.word (StreamFree.left r.free) := hr.predecessor
  refine ⟨w64,?_,?_,h.flags,h.kind,d.target,d.tag,d.extent,d.start,d.used,
    ⟨w64,h.flags,d.front,d.queue⟩,⟨d.connections,h.streams,d.count,pe,d.peers⟩,
    h.header,d.owner,h.kind,h.peer,h.tail,h.bytes,h.next,d.prev,h.proposals,h.rpc,lk,d.right,
    ?_,?_,?_,fun present => ⟨h.outbound present,h.inbound present,h.rowFlags present⟩,
    w64,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [BitVec.add_assoc]; exact w224
  · rw [BitVec.add_assoc,hr.closed]; exact w232
  · rw [owner]; exact live
  · rw [owner]; exact cursor
  · rw [owner]; exact current
  · rw [BitVec.add_assoc]; exact w72
  · rw [BitVec.add_assoc]; exact w80
  · rw [BitVec.add_assoc]; exact w88
  · rw [BitVec.add_assoc,owner]; exact w96
  · rw [BitVec.add_assoc,← predecessor]; exact w104
  · rw [BitVec.add_assoc]; exact w112
  · rw [BitVec.add_assoc]; exact w120
  · rw [BitVec.add_assoc]; exact w128
  · rw [BitVec.add_assoc]; exact w136
  · rw [BitVec.add_assoc]; exact w144
  · rw [BitVec.add_assoc]; exact w152
  · rw [BitVec.add_assoc]; exact w160
  · rw [BitVec.add_assoc,hr.first]; exact w168
  · rw [BitVec.add_assoc]; exact w176
  · rw [BitVec.add_assoc]; exact w184
  · rw [BitVec.add_assoc]; exact w192
  · intro present
    rw [BitVec.add_assoc]; exact tr.read 200 (r.free.outbound) (by rw [envelope, if_neg present]; rfl)
  · intro present
    rw [BitVec.add_assoc]; exact tr.read 208 (r.free.inbound) (by rw [envelope, if_neg present]; rfl)
  · intro present
    rw [BitVec.add_assoc]; exact tr.read 216 (r.free.flags) (by rw [envelope, if_neg present]; rfl)

end Libp2p.ConnTeardown
