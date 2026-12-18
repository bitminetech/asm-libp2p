import Models.NsMixHashMaterial
import UpstreamSHA.Proofs.Baseline

namespace Libp2p.NsMixHash
open Crypto.Baseline (Region)

structure Layout where
  wrapper : Region
  callee : Region
  key : Word
  transcript : Word
  pack : Word
  below : Nat
  above : Nat

namespace Layout

def owned (q : Layout) : Region := ⟨q.pack - word q.below, q.below + q.above⟩
def temporary (q : Layout) : Region := ⟨q.transcript + 24, 32⟩
def child (q : Layout) : Region := ⟨q.pack - word q.below, q.below⟩
def state (q : Layout) : Region := ⟨q.key, 32⟩
def input (q : Layout) : Region := ⟨q.transcript, 65592⟩

structure Valid (q : Layout) : Prop where
  packAligned : q.pack.toNat % 16 = 0
  keyAligned : q.key.toNat % 8 = 0
  transcriptAligned : q.transcript.toNat % 8 = 0
  low : q.below ≤ q.pack.toNat
  high : q.pack.toNat + q.above ≤ 2^64
  wrapper : q.wrapper.Valid
  callee : q.callee.Valid
  key : q.state.Valid
  transcript : q.input.Valid
  code : q.wrapper.Disjoint q.callee
  separate : q.state.Disjoint q.input
  inputText : q.input.Disjoint q.wrapper
  inputSha : q.input.Disjoint q.callee
  keyText : q.state.Disjoint q.wrapper
  keySha : q.state.Disjoint q.callee
  stackText : q.owned.Disjoint q.wrapper
  stackSha : q.owned.Disjoint q.callee
  stackKey : q.owned.Disjoint q.state
  stackTranscript : q.owned.Disjoint q.input

structure Access (q : Layout) (m : Arm64.Memory) : Prop where
  keyRead : ∀ a, q.state.Contains a → m.canRead a 1 = true
  keyWrite : ∀ a, q.state.Contains a → m.canWrite a 1 = true
  transcriptRead : ∀ a, q.input.Contains a → m.canRead a 1 = true
  transcriptWrite : ∀ a, q.input.Contains a → m.canWrite a 1 = true
  stackRead : ∀ a, q.owned.Contains a → m.canRead a 1 = true
  stackWrite : ∀ a, q.owned.Contains a → m.canWrite a 1 = true

end Layout

structure Stable (q : Layout) (m t : Arm64.Memory) : Prop where
  frame : ∀ a, ¬q.owned.Contains a → ¬q.temporary.Contains a → t.cells a = m.cells a
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true

end Libp2p.NsMixHash
