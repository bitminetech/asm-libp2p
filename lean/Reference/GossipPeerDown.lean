import Reference.MeshRemove
import Reference.PromiseDropPeer
import Reference.TopicTidy

namespace Libp2p.GossipPeerDown

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := ScoreMeshLeave.Profile

structure Row where
  leave : MeshRemove.Request
  peers : Word
  fanout : Word

structure Request where
  peer : Word
  now : Word
  scoring : Word
  cellOffset : Nat
  topicOffset : Nat
  promiseOffset : Nat
  extent : Nat
  promises : List Word
  rows : List Row

def active (r : Row) := r.leave.departure.used ≠ 0
def joined (r : Row) := ScoreMeshLeave.joined r.leave.departure
instance (r : Row) : Decidable (active r) := by unfold active; infer_instance
instance (r : Row) : Decidable (joined r) := by unfold joined; infer_instance

def member (r : Row) :=
  if joined r then MeshRemove.remaining r.leave else r.leave.departure.member

def mesh (r : Row) := if joined r then r.leave.mesh - 1 else r.leave.mesh

def peers (r : Row) := r.peers - (member r &&& 1)
def fanout (r : Row) := r.fanout - ((member r >>> 2) &&& 1)

def released (r : Row) :=
  TopicTidy.releases r.leave.departure.flags (peers r) (mesh r) (fanout r)

instance (r : Row) : Decidable (released r) := by
  unfold released TopicTidy.releases
  infer_instance

def validRow (q : Request) (r : Row) : Prop :=
  r.leave.departure.now = q.now ∧ r.leave.departure.scoring = q.scoring ∧
  (active r → (joined r → MeshRemove.valid r.leave) ∧
    (member r &&& 1) ≤ r.peers ∧ ((member r >>> 2) &&& 1) ≤ r.fanout)

def finishRow {M : Type} (write : M → Word → Word → M) (c t : Word) (r : Row) (m : M) :=
  let m := write (write (write m (t+312) (peers r)) (t+296) (fanout r)) c 0
  if released r then write m t 0 else m

def update {M : Type} (p : Profile) (write : M → Word → Word → M)
    (c t : Word) (r : Row) (m : M) :=
  if active r then
    let m := if joined r then MeshRemove.update p r.leave write c t m else m
    finishRow write c t r m
  else m

def visit {M : Type} (p : Profile) (write : M → Word → Word → M) :
    Word → Word → List Row → M → M
  | _, _, [], m => m
  | c, t, r :: rest, m => visit p write (c+64) (t+456) rest (update p write c t r m)

def reference {M : Type} (p : Profile) (write : M → Word → Word → M)
    (state : Word) (q : Request) (m : M) : Word × List Word × M :=
  (0, PromiseDropPeer.updated q.peer q.promises,
    visit p write (state + word q.cellOffset) (state + word q.topicOffset) q.rows m)

end Libp2p.GossipPeerDown
