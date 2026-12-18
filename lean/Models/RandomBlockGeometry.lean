import Models.RandomBlockMaterial
import UpstreamSHA.Proofs.Baseline

namespace Libp2p.RandomBlock
open Crypto.Baseline (Region)

structure Layout where
  wrapper : Region
  callee : Region
  dst : Word
  drbg : Word
  pack : Word
  below : Nat
  above : Nat

namespace Layout

def owned (q : Layout) : Region := ⟨q.pack - word q.below, q.below + q.above⟩
def temporary (q : Layout) : Region := ⟨q.pack, 64⟩
def child (q : Layout) : Region := ⟨q.pack - word q.below, q.below⟩
def state (q : Layout) : Region := ⟨q.dst, 32⟩
def input (q : Layout) : Region := ⟨q.drbg, 40⟩
def counter (q : Layout) : Region := ⟨q.drbg + 32,8⟩

structure Valid (q : Layout) : Prop where
  packAligned : q.pack.toNat % 16 = 0
  dstAligned : q.dst.toNat % 8 = 0
  drbgAligned : q.drbg.toNat % 8 = 0
  low : q.below ≤ q.pack.toNat
  high : q.pack.toNat + q.above ≤ 2^64
  room : 64 ≤ q.above
  wrapper : q.wrapper.Valid
  callee : q.callee.Valid
  dst : q.state.Valid
  drbg : q.input.Valid
  code : q.wrapper.Disjoint q.callee
  separate : q.state.Disjoint q.input
  inputText : q.input.Disjoint q.wrapper
  inputSha : q.input.Disjoint q.callee
  dstText : q.state.Disjoint q.wrapper
  dstSha : q.state.Disjoint q.callee
  stackText : q.owned.Disjoint q.wrapper
  stackSha : q.owned.Disjoint q.callee
  stackDst : q.owned.Disjoint q.state
  stackDrbg : q.owned.Disjoint q.input

structure Access (q : Layout) (m : Arm64.Memory) : Prop where
  dstWrite : ∀ a, q.state.Contains a → m.canWrite a 1 = true
  drbgRead : ∀ a, q.input.Contains a → m.canRead a 1 = true
  drbgWrite : ∀ a, q.input.Contains a → m.canWrite a 1 = true
  stackRead : ∀ a, q.owned.Contains a → m.canRead a 1 = true
  stackWrite : ∀ a, q.owned.Contains a → m.canWrite a 1 = true

end Layout

structure Stable (q : Layout) (m t : Arm64.Memory) : Prop where
  frame : ∀ a, ¬q.owned.Contains a → t.cells a = m.cells a
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true

structure Rest (q : Layout) (m t : Arm64.Memory) : Prop where
  frame : ∀ a, ¬q.owned.Contains a → ¬q.counter.Contains a →  t.cells a = m.cells a
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true


def nextCount (q : Layout) (m : Arm64.Memory) := successor (m.read64 (q.drbg+32))

def commit (q : Layout) (m t : Arm64.Memory) :=
  t.write64 (q.drbg+32) (nextCount q m)

end Libp2p.RandomBlock
