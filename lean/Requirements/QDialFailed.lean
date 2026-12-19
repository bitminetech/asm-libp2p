import Reference.QDialFailed
import Requirements.ConnFree
import Requirements.ConnTeardown

namespace Libp2p.QDialFailed

structure Args where
  state : Word
  input : Word
  actions : Word
  now : Word
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x
def Args.extent (a : Args) := a.q.lookup.extent
def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.state,a.extent),(a.input,16),(a.actions,a.q.capacity),(a.now,8)]
def Args.data (a : Args) (x : Word) := ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x
def Args.writes (a : Args) (x : Word) :=
  covers a.state a.extent x ∨ covers a.actions a.q.capacity x

def Args.connection (a : Args) := a.state + word (offset a.q)
def Args.teardown (a : Args) (f : Word) : ConnTeardown.Args :=
  ⟨a.state,f+40,a.actions,a.now,a.q.close⟩

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2
  valid : Conn.Valid a.extent a.q.lookup.geometry
  release : active a.q → ConnFree.Valid a.q.free ∧
    a.q.free.slot = offset a.q ∧ a.q.free.heap.extent = a.extent
  setup : active a.q → ConnTeardown.conn a.q.close = offset a.q ∧
    a.q.close.reason = QReason.translate a.q.raw ∧ a.q.close.rx.extent = a.extent ∧ a.q.close.capacity = a.q.capacity

structure Inputs (a : Args) (read : Word → Word) : Prop where
  handle : read a.input = a.q.lookup.handle
  raw : read (a.input+8) = a.q.raw
  flags : offset a.q ≠ 0 → read (a.connection+8) = a.q.lookup.flags
  phaseWord : offset a.q ≠ 0 → masked a.q ≠ 0 → read a.connection >>> 32 = (phase a.q).setWidth 64
  time : active a.q → read a.now = a.q.close.now

inductive Args.readWord (a : Args) : Word → Prop
  | flags (hit : offset a.q ≠ 0) : a.readWord (a.connection+8)
  | header (hit : offset a.q ≠ 0) : a.readWord a.connection

/-- Outside the private frame only callees perform writes. -/
inductive Args.editWord (_a : Args) : Word → Prop

end Libp2p.QDialFailed
