import Requirements.VarintGetRISCV64Equal

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private structure Evidence (p : Placement) (base source extent output stop : Address)
    (s : Machine) (input : List UInt8) (final : Machine) (trace : List Observation) : Prop where
  execution : Run base stop s trace final
  returned : final.regs.get? .PC = some stop
  kept : Kept s final
  outputWords : OutputMatches p s final output input
  frame : OutputFrame p s final output
  bound : trace.length ≤ 132
  publicTrace : PublicTrace base source extent output input trace

private theorem across {post : Placement → Address → Address → Address → Address → Address →
    Machine → List UInt8 → Machine → List Observation → Prop}
    (prove : ∀ p base source extent output stop s input final trace,
      CallInput p s base source extent output stop input → KnownGPR s →
      Evidence p base source extent output stop s input final trace →
      post p base source extent output stop s input final trace) :
    AcrossCalls post := by
  intro p base source extent output stop s input call known
  obtain ⟨trace, final, run, kept, returned, status, memory, frame, bound, data, code⟩ := exact_call call
  exact ⟨final, trace, run, returned, prove p base source extent output stop s input final trace call known
    ⟨run, returned, kept, ⟨status, memory⟩, frame, bound, ⟨code, data⟩⟩⟩

theorem equal : Equal requirements := by
  have termination : TerminationClaim := across (fun _ _ _ _ _ _ _ _ _ _ _ _ proof => proof.bound)
  refine {
    reference := across (fun _ _ _ _ _ _ _ _ _ _ _ _ proof => proof.outputWords)
    abi := across (fun _ _ _ _ _ _ _ _ _ _ _ _ proof => proof.kept)
    memorySafety := across (fun _ _ _ _ _ _ _ _ _ _ _ _ proof => ⟨proof.publicTrace.2, proof.frame⟩)
    termination := termination
    concurrency := across ?_
    publicTrace := across (fun _ _ _ _ _ _ _ _ _ _ _ _ proof => proof.publicTrace)
    disclosure := across (fun _ _ _ _ _ _ _ _ _ _ _ _ proof =>
      ⟨proof.outputWords, proof.frame, proof.publicTrace, proof.kept⟩)
    timing := ⟨by decide +kernel, termination⟩
    effects := across (fun _ _ _ _ _ _ _ _ _ _ _ _ proof => proof.kept) }
  intro p base source extent output stop s input final trace call known proof slots count safe
  exact proof.execution.schedule call.boundary call.returnReg ⟨⟨Stable.refl p s, call.image⟩, known⟩
    (owned_call proof.publicTrace.2) proof.returned slots count
    (fun batch member w inBatch => safe w (List.mem_flatten.mpr ⟨batch, member, inBatch⟩))

#print axioms equal

end Libp2p.VarintGet.RISCV64
