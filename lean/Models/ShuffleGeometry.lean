import Models.RandomBelowGeometry
import Reference.Shuffle

namespace Libp2p.Shuffle

structure Plan where
  sp : Word
  rangePtr : Word
  selected : Word
  last : Word

open Crypto.Baseline (Region)

structure Layout where
  wrapper : Region
  inner : RandomBelow.Layout
  dataPtr : Word
  rangePtr : Word
  first : Nat
  count : Nat

namespace Layout

def sp (q : Layout) := q.inner.slot
def drbg (q : Layout) := q.inner.child.drbg
def stack (q : Layout) : Region := ⟨q.sp,48⟩
def peers (q : Layout) : Region := ⟨q.dataPtr,262144⟩
def args (q : Layout) : Region := ⟨q.rangePtr,16⟩
def start (q : Layout) := q.dataPtr + word (4*q.first)
def addr (q : Layout) (i : Nat) := q.start + word (4*i)
def cell (q : Layout) (i : Nat) : Region := ⟨q.addr i,4⟩
def plan (q : Layout) (i j : Nat) : Plan := ⟨q.sp,q.rangePtr,q.addr i,q.addr j⟩
def fixed (q : Layout) := q.plan 0 0

def Nested (q : Layout) (p : Word) := q.inner.localArea.Contains p ∨ q.inner.child.owned.Contains p
def Code (q : Layout) (p : Word) := q.wrapper.Contains p ∨ q.inner.wrapper.Contains p ∨
  q.inner.child.wrapper.Contains p ∨ q.inner.child.callee.Contains p
def Active (q : Layout) (p : Word) := ∃ i, i < q.count ∧ (q.cell i).Contains p
def Scratch (q : Layout) (p : Word) := q.stack.Contains p ∨ q.Nested p
def Writes (q : Layout) (p : Word) := q.Scratch p ∨ q.inner.child.counter.Contains p ∨ q.Active p
def DrawWrites (q : Layout) (p : Word) :=
  q.Nested p ∨ q.inner.child.counter.Contains p ∨ q.inner.selection.Contains p

structure Valid (q : Layout) : Prop where
  wrapper : q.wrapper.Valid
  inner : q.inner.Valid
  stack : q.stack.Valid
  peers : q.peers.Valid
  args : q.args.Valid
  fit : q.first + q.count ≤ 65536
  aligned : q.dataPtr.toNat % 8 = 0
  alignedArgs : q.rangePtr.toNat % 8 = 0
  separateText : ∀ p, q.wrapper.Contains p → ¬q.inner.wrapper.Contains p ∧
    ¬q.inner.child.wrapper.Contains p ∧ ¬q.inner.child.callee.Contains p
  text : ∀ p, q.Code p → ¬q.stack.Contains p ∧ ¬q.Nested p ∧ ¬q.inner.child.input.Contains p ∧
    ¬q.peers.Contains p ∧ ¬q.args.Contains p
  localStack : ∀ p, q.stack.Contains p → ¬q.Nested p
  input : ∀ p, q.inner.child.input.Contains p → ¬q.Scratch p
  data : ∀ p, q.peers.Contains p → ¬q.Scratch p ∧ ¬q.inner.child.input.Contains p
  range : ∀ p, q.args.Contains p → ¬q.Scratch p ∧ ¬q.inner.child.input.Contains p ∧ ¬q.peers.Contains p

structure Access (q : Layout) (m : Arm64.Memory) : Prop where
  inner : q.inner.Access m
  stackRead : ∀ p, q.stack.Contains p → m.canRead p 1 = true
  stackWrite : ∀ p, q.stack.Contains p → m.canWrite p 1 = true
  input : ∀ p, q.args.Contains p → m.canRead p 1 = true
  read : ∀ p, q.peers.Contains p → m.canRead p 1 = true
  write : ∀ p, q.peers.Contains p → m.canWrite p 1 = true

def key (q : Layout) (m : Arm64.Memory) : Key :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read8 (q.drbg + word i.val))
def counter (q : Layout) (m : Arm64.Memory) := m.read64 (q.drbg+32)
def items (q : Layout) (m : Arm64.Memory) (i : Nat) := m.read32 (q.addr i)

end Layout

structure Delta (P : Word → Prop) (m t : Arm64.Memory) : Prop where
  cells : ∀ p, ¬P p → t.cells p = m.cells p
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true
  write : ∀ a n, m.canWrite a n = true → t.canWrite a n = true

structure Result (q : Layout) (m t : Arm64.Memory) (n : Nat) : Prop where
  frame : Delta q.Writes m t
  count : q.counter t = next (q.counter m) n
  values : ∀ i, i < q.count → q.items t i = reference (q.key m) (q.counter m) n (q.items m) i

def swap (q : Layout) (m : Arm64.Memory) (i j : Nat) :=
  (m.write32 (q.addr i) (q.items m j)).write32 (q.addr j) (q.items m i)

end Libp2p.Shuffle
