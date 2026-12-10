import Requirements.VarintGetX86_64Equal

namespace Libp2p.VarintGet.X86_64

open X86
open Discv5.Baseline (Equal)

private structure Evidence (base : Val) (s final : Cpu) (input : List UInt8)
    (trace : List Observation) : Prop where
  returned : FirstReturn base (returnAddress s) s trace final
  pc : final.rip = returnAddress s
  running : final.ms = none
  kept : preservedState final = preservedState s
  stack : final.regs.get .rsp = s.regs.get .rsp + 8
  output : OutputMatches s final input
  frame : OutputFrame s final
  bound : trace.length ≤ 151
  publicTrace : PublicTrace base s input trace

private theorem across {post : Val → Cpu → List UInt8 → Cpu → List Observation → Prop}
    (prove : ∀ base s input final trace, Evidence base s final input trace → post base s input final trace) :
    AcrossCalls post := by
  intro base s input call
  obtain ⟨trace, final, returned, run, pc, running, status, stack, memory, frame, bound, data, pcs, widths⟩ :=
    exact_call base s input call
  exact ⟨final, trace, returned, prove base s input final trace
    ⟨returned, pc, running, run.preserved, stack, ⟨status, memory⟩, frame, bound, ⟨pcs, widths, data⟩⟩⟩

theorem equal : Equal requirements := by
  have termination : TerminationClaim := across (fun _ _ _ _ _ proof => proof.bound)
  exact {
    reference := across (fun _ _ _ _ _ proof => proof.output)
    abi := across (fun _ _ _ _ _ proof => ⟨proof.pc, proof.running, proof.stack, proof.kept⟩)
    memorySafety := across (fun _ _ _ _ _ proof => ⟨proof.publicTrace.2.2, proof.frame⟩)
    termination := termination
    concurrency := across (fun _ _ _ _ _ proof => proof.returned.schedule)
    publicTrace := across (fun _ _ _ _ _ proof => proof.publicTrace)
    disclosure := across (fun _ _ _ _ _ proof => ⟨proof.output, proof.frame, proof.publicTrace, proof.kept⟩)
    timing := ⟨by decide +kernel, termination⟩
    effects := ⟨by decide +kernel, across (fun _ _ _ _ _ proof => proof.kept)⟩ }

#print axioms equal

end Libp2p.VarintGet.X86_64
