import Reference.OnDisconnect
import Requirements.ConnClose

namespace Libp2p.OnDisconnect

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


def Args.peer (a : Args) := a.state + word (lookup a.q)
def Args.close (a : Args) (f : Word) (r : Round) : ConnClose.Args :=
  ⟨a.state,f+40,a.actions,a.now,r.request⟩

structure ValidRound (q : Request) (r : Round) (pos : Nat) : Prop where
  reason : r.request.close.reason = 7
  selected : ConnClose.offset r.request = pos
  extent : r.request.extent = q.extent
  capacity : r.request.capacity = q.capacity
  fits : pos + 1680 ≤ q.extent
  length : r.entries.length = q.last.entries.length

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2
  peers : Peer.Valid a.extent a.q.peers
  headerFits : 2008 ≤ a.extent
  found : lookup a.q ≠ 0 → lookup a.q + 184 ≤ a.extent
  primary : lookup a.q ≠ 0 → a.q.primary < a.q.last.entries.length
  limit : lookup a.q ≠ 0 → a.q.secondary.length < a.q.last.entries.length
  drain : lookup a.q ≠ 0 → ∀ r ∈ a.q.secondary,
    other a.q r ≠ 0 ∧ ValidRound a.q r (other a.q r)
  finish : lookup a.q ≠ 0 → other a.q a.q.last = 0 ∧ ValidRound a.q a.q.last (first a.q)

structure Inputs (a : Args) (read : Word → Word) : Prop where
  handle : read a.input = a.q.handle
  headers : ∀ i, i < a.q.peers.count →
    read (a.state+word (a.q.peers.start+i*184)) = a.q.headers (a.q.peers.start+i*184)
  primary : lookup a.q ≠ 0 → read (a.peer+8) = word a.q.primary
  table : read (a.state+1296) = word a.q.connections

inductive Args.readWord (a : Args) : Word → Prop
  | handle : a.readWord a.input
  | primary (found : lookup a.q ≠ 0) : a.readWord (a.peer+8)
  | table : a.readWord (a.state+1296)

def Args.editWord (_a : Args) (_x : Word) : Prop := False

end Libp2p.OnDisconnect
