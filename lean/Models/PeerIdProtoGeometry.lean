import Models.PeerIdProtoMaterial
import UpstreamSHA.Proofs.Baseline

namespace Libp2p.PeerIdProto
open Crypto.Baseline (Region)

structure Layout where
  wrapper : Region
  callee : Region
  dst : Word
  transcript : Word
  pack : Word
  below : Nat
  above : Nat

namespace Layout

def owned (q : Layout) : Region := ⟨q.pack - word q.below, q.below + q.above⟩
def key (q : Layout) := q.dst + 8
def temporary (q : Layout) : Region := ⟨q.dst, 56⟩
def child (q : Layout) : Region := ⟨q.pack - word q.below, q.below⟩
def state (q : Layout) : Region := ⟨q.key, 32⟩
def input (q : Layout) : Region := ⟨q.transcript, 152⟩

structure Valid (q : Layout) : Prop where
  packAligned : q.pack.toNat % 16 = 0
  dstAligned : q.dst.toNat % 8 = 0
  transcriptAligned : q.transcript.toNat % 8 = 0
  low : q.below ≤ q.pack.toNat
  high : q.pack.toNat + q.above ≤ 2^64
  wrapper : q.wrapper.Valid
  callee : q.callee.Valid
  dst : q.temporary.Valid
  transcript : q.input.Valid
  code : q.wrapper.Disjoint q.callee
  separate : q.temporary.Disjoint q.input
  inputText : q.input.Disjoint q.wrapper
  inputSha : q.input.Disjoint q.callee
  dstText : q.temporary.Disjoint q.wrapper
  dstSha : q.temporary.Disjoint q.callee
  stackText : q.owned.Disjoint q.wrapper
  stackSha : q.owned.Disjoint q.callee
  stackDst : q.owned.Disjoint q.temporary
  stackTranscript : q.owned.Disjoint q.input

structure Access (q : Layout) (m : Arm64.Memory) : Prop where
  dstWrite : ∀ a, q.temporary.Contains a → m.canWrite a 1 = true
  transcriptRead : ∀ a, q.input.Contains a → m.canRead a 1 = true
  stackRead : ∀ a, q.owned.Contains a → m.canRead a 1 = true
  stackWrite : ∀ a, q.owned.Contains a → m.canWrite a 1 = true

end Layout

structure Stable (q : Layout) (m t : Arm64.Memory) : Prop where
  frame : ∀ a, ¬q.owned.Contains a → ¬q.temporary.Contains a → t.cells a = m.cells a
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true

end Libp2p.PeerIdProto
