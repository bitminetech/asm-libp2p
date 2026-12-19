import Reference.GossipPeerDown
import Requirements.MeshRemove

namespace Libp2p.GossipPeerDown

structure Args where
  state : Word
  request : Word
  q : Request

def Args.cell (a : Args) := a.state + word a.q.cellOffset
def Args.topic (a : Args) := a.state + word a.q.topicOffset
def Args.table (a : Args) := a.state + word a.q.promiseOffset
def Args.time (a : Args) := a.request + 8
def Args.scoring (a : Args) := a.state + 920

def covers (b : Word) (n : Nat) (p : Word) := ∃ i < n, p = b + word i
def disjoint (b : Word) (n : Nat) (c : Word) (k : Nat) :=
  ∀ x, covers b n x → ¬covers c k x

def cellWord (c x : Word) := x = c ∨ x = c+8 ∨ x = c+32 ∨ x = c+40
def topicWord (t x : Word) :=
  x = t ∨ x = t+8 ∨ x = t+288 ∨ x = t+296 ∨ x = t+312 ∨ x = t+392 ∨ x = t+408
def rowWord (c t x : Word) := cellWord c x ∨ topicWord t x
def rowWrite (c t x : Word) :=
  x = c ∨ x = c+40 ∨ x = t ∨ x = t+288 ∨ x = t+296 ∨ x = t+312

/-- A suffix of the two simultaneous walks, including the final one-past cursor. -/
inductive Suffix : Word → Word → List Row → Word → Word → List Row → Prop
  | here (c t rs) : Suffix c t rs c t rs
  | later {c t rs d u tail} (r : Row) (rest : Suffix (c+64) (t+456) rs d u tail) :
      Suffix c t (r :: rs) d u tail

def Args.atRow (a : Args) (c t : Word) (r : Row) :=
  ∃ rs, Suffix a.cell a.topic a.q.rows c t (r :: rs)
def Args.promise (a : Args) (x : Word) :=
  ∃ i < PromiseDropPeer.capacity, x = PromiseDropPeer.record a.table i
def Args.dataWord (a : Args) (x : Word) :=
  x = a.scoring ∨ x = a.state+1440 ∨ a.promise x ∨
  ∃ c t r, a.atRow c t r ∧ rowWord c t x
def Args.input (a : Args) (x : Word) :=
  x = a.request ∨ x = a.time ∨ x = a.request+16 ∨ x = a.request+24 ∨ x = a.request+32
def Args.mutable (a : Args) (x : Word) :=
  a.promise x ∨ ∃ c t r, a.atRow c t r ∧ rowWrite c t x
def Args.changes (a : Args) (x : Word) :=
  ∃ y, a.mutable y ∧ covers y 8 x

structure Geometry (a : Args) : Prop where
  promiseLayout : PromiseDropPeer.Geometry a.state a.request a.q.extent a.q.promiseOffset
  requestExtent : a.request.toNat + 40 ≤ 2^64
  privateState : disjoint a.state a.q.extent a.request 40
  topicsAligned : a.q.topicOffset % 8 = 0
  cellsAligned : a.q.cellOffset % 8 = 0
  topicsFit : a.q.topicOffset + 456*a.q.rows.length ≤ a.q.extent
  cellsFit : a.q.cellOffset + 64*a.q.rows.length ≤ a.q.extent
  countFits : a.q.rows.length < 2^64
  promises : a.q.promises.length = PromiseDropPeer.capacity
  withinState : ∀ x, a.dataWord x → ∀ b, covers x 8 b → covers a.state a.q.extent b
  withinInput : ∀ x, a.input x → ∀ b, covers x 8 b → covers a.request 40 b
  layout : ∀ c t r, a.atRow c t r → MeshRemove.Buffers c t a.time a.scoring
  valid : ∀ c t r, a.atRow c t r → validRow a.q r
  apart : ∀ c t r, a.atRow c t r → ∀ x, rowWord c t x →
    x ≠ a.scoring ∧ ¬a.promise x
  separate : ∀ c t r rs, Suffix a.cell a.topic a.q.rows c t (r :: rs) →
    ∀ d u z zs, Suffix (c+64) (t+456) rs d u (z :: zs) →
      ∀ x, rowWrite c t x → ¬rowWord d u x

structure Fields (a : Args) (read : Word → Word) (c t : Word) (r : Row) : Prop where
  mesh : MeshRemove.Inputs read c t a.time a.scoring r.leave
  peers : read (t+312) = r.peers
  fanout : read (t+296) = r.fanout

def Pending (a : Args) (read : Word → Word) (c t : Word) (rs : List Row) :=
  ∀ d u r tail, Suffix c t rs d u (r :: tail) → Fields a read d u r

structure Inputs (a : Args) (read : Word → Word) : Prop where
  id : read a.request = a.q.peer
  now : read a.time = a.q.now
  scoring : read a.scoring = a.q.scoring
  count : read (a.request+16) = word a.q.rows.length
  cell : read (a.request+24) = word a.q.cellOffset
  topic : read (a.request+32) = word a.q.topicOffset
  header : read (a.state+1440) = word a.q.promiseOffset
  promises : ∀ i (_hi : i < PromiseDropPeer.capacity),
    a.q.promises[i]? = some (read (PromiseDropPeer.record a.table i))
  rows : Pending a read a.cell a.topic a.q.rows

end Libp2p.GossipPeerDown
