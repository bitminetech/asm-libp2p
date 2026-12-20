import Reference.YamuxFrame
import Requirements.MuxError
import Requirements.MuxEndFrame
import Requirements.YamuxStream

namespace Libp2p.YamuxFrame

structure Args where
  state : Word
  input : Word
  actions : Word
  now : Word
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x
def Args.extent (a : Args) := a.q.extent
def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.state,a.extent),(a.input,8),(a.actions,a.q.capacity),(a.now,8)]
def Args.data (a : Args) (x : Word) := ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x
def Args.writes (a : Args) (x : Word) :=
  covers a.state a.extent x ∨ covers a.actions a.q.capacity x


def Args.connection (a : Args) := a.state + word (offset a.q)
def Args.row (a : Args) := a.state + lookup a.q
def Args.gossip (a : Args) :=
  a.state + (a.q.finish.kill.free.peer * 184 + word a.q.finish.kill.free.peers)
def Args.failure (a : Args) : MuxError.Args := ⟨a.state,a.input,a.actions,a.now,a.q.error⟩
def selecting (q : Request) := version q = 0 ∧ kind q < pingKind ∧ wire q ≠ 0
def found (q : Request) := selecting q ∧ lookup q ≠ -1 ∧ lookup q ≠ 0
def closing (q : Request) := found q ∧ (kind q ≠ 0 ∨ (amount q ≤ q.receive ∧ amount q = 0))

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2
  valid : offset a.q + 1680 ≤ a.extent
  start : 2008 ≤ offset a.q
  search : selecting a.q → YamuxStream.Valid a.q.stream ∧ a.q.stream.stream.extent = a.extent ∧
    YamuxStream.conn a.q.stream = word (offset a.q) ∧ a.q.stream.stream.wire = wire a.q ∧
    a.q.stream.side = side a.q
  rowFit : found a.q → (lookup a.q).toNat + 80 ≤ a.extent
  endFrame : closing a.q → MuxEndFrame.Valid a.q.finish ∧ a.q.finish.extent = a.extent ∧
    a.q.finish.connection = offset a.q ∧ a.q.finish.current = index a.q ∧
    a.q.finish.flags = flags a.q ∧ a.q.finish.live = 1 ∧
    StreamKill.slot a.q.finish.kill = lookup a.q

structure Inputs (a : Args) (read : Word → Word) : Prop where
  selected : read a.input = word (offset a.q)
  first : read (a.connection+1432) = a.q.first
  second : read (a.connection+1440) = a.q.second
  count : read (a.connection+1496) = a.q.count
  low : read (a.connection+1504) = a.q.low
  high : read (a.connection+1512) = a.q.high

inductive Args.readWord (a : Args) : Word → Prop
  | selected : a.readWord a.input
  | stateWord {p : Word} (h : ∀ x, covers p 8 x → covers a.state a.extent x) : a.readWord p

inductive Args.editWord (a : Args) : Word → Prop
  | field {i : Nat} (h : i = 1464 ∨ i = 1472 ∨ i = 1480 ∨ i = 1496 ∨ i = 1504 ∨ i = 1512) : a.editWord (a.connection+word i)
  | send (h : found a.q) : a.editWord (a.row+64)

end Libp2p.YamuxFrame
