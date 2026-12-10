import Proofs.VarintLengthRISCV64

namespace Libp2p.VarintLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline

/-- Dispatch the decoded instruction using Sail's original execute function.
    A compressed instruction first expands to a scalar instruction. -/
noncomputable def upstreamExecute (site : Site) : SailM ExecutionResult :=
  match site.encoding with
  | .base _ => execute site.instr
  | .compressed _ => do
    match ← execute site.instr with
    | .ExecuteAs scalar => execute scalar
    | result => pure result

/-- The leaf selector is equal to Sail's original dispatch at every image site. -/
theorem upstream_dispatch (site : Site) (member : site ∈ sites) :
    upstreamExecute site = executeLeaf site.instr := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

end Libp2p.VarintLength.RISCV64
