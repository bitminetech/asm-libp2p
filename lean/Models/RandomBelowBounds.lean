import Models.RandomBelowGeometry

namespace Libp2p.RandomBelow
open Arm64

structure Prepared (q : Layout) (m t : Memory) : Prop where
  frame : ∀ p, ¬q.localArea.Contains p → ¬q.child.owned.Contains p → t.cells p = m.cells p
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true

def Frame (q : Layout) (s t : Crypto.Baseline.Memory) :=
  ∀ a, ¬q.localArea.Contains a → ¬q.child.owned.Contains a → ¬q.child.counter.Contains a →
    ¬q.selection.Contains a → t a = s a

def bound (q : Layout) (m : Memory) := m.read64 q.slot
def seed (q : Layout) (m : Memory) := RandomBlock.seedAt m.read8 q.child.drbg
def index (q : Layout) (m : Memory) := reference (seed q m) (bound q m)
def Agreement (q : Layout) (m t : Memory) :=
  t.read64 q.slot = index q m ∧ (index q m).toNat < (bound q m).toNat ∧
    t.read64 (q.child.drbg+32) = RandomBlock.nextCount q.child m

def SamePlacement (q r : Layout) :=
  q.pack = r.pack ∧ q.slot = r.slot ∧ q.child.drbg = r.child.drbg

def Within (q : Layout) (a : Crypto.ARM64.Imported.DataAccess) : Prop :=
  (∃ k : Nat, k + a.bytes ≤ q.size ∧ a.address = q.pack + word k) ∨
  (a.address = q.slot ∧ a.bytes = 8) ∨
  (a.write = true ∧ a.address = q.child.pack + word 72 ∧ a.bytes = 8 ∧ 80 ≤ q.child.above)

def Covered (q : Layout) (xs : List Crypto.ARM64.Imported.DataAccess) := ∀ a ∈ xs, Within q a


end Libp2p.RandomBelow
