import Lean.Elab.Term
import Proofs.ListOutboundX86_64Concurrency

namespace Libp2p.KeepOutbound.X86_64

open X86
open VarintLength.X86_64 (RelatedPatch)

/-- Kernel-check the existing lookup replay edge without changing the pinned lookup module. -/
local elab "lookup_replay_proof" : term =>
  let provider := Lean.Name.num `_private.Proofs.ListOutboundX86_64Concurrency 0
  let theoremName := `Libp2p.ListOutbound.X86_64.step_replay
  pure (Lean.mkConst (theoremName.replacePrefix Lean.Name.anonymous provider))

theorem lookup_replay {base : Val} {s after patched : Cpu} {event : ListOutbound.X86_64.Event}
    {a : Val} {b : BitVec 8}
    (current : ListOutbound.X86_64.ObservedStep base s after event) (related : RelatedPatch s patched a b)
    (code : ∀ i < ListOutbound.X86_64.image.length, base + BitVec.ofNat 64 i ≠ a)
    (data : ∀ write address n, (write, address, n) ∈ event.2 →
      ∀ i < n, address + BitVec.ofNat 64 i ≠ a) :
    ∃ next, ListOutbound.X86_64.ObservedStep base patched next event ∧ RelatedPatch after next a b := by
  exact lookup_replay_proof current related code data

end Libp2p.KeepOutbound.X86_64
