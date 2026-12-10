import Requirements.VarintGetARM64Equal

namespace Libp2p.VarintGet.ARM64

open Arm64
open Discv5.Baseline (Equal)
open VarintPut.ARM64 (ambient)

private structure Evidence (base : Word) (s final : State) (input : List UInt8) (trace : List Event) : Prop where
  completed : CallResult base s final input trace
  bound : trace.length ≤ 122
  kept : ∀ reg, PreservedReg reg → final.readReg64 reg = s.readReg64 reg
  frame : OutputFrame s final
  ambientKept : ambient final = ambient s

private theorem across {post : Word → State → List UInt8 → State → List Event → Prop}
    (prove : ∀ base s input final trace, Evidence base s final input trace → post base s input final trace) :
    AcrossCalls post := by
  intro base s input call
  obtain ⟨final, trace, result⟩ := execute_call base s input call
  have lengths := congrArg List.length result.instructionTrace
  simp only [List.length_map] at lengths
  have frame : OutputFrame s final := by
    intro address apart
    rw [result.output]
    exact resultMemory_frame s input address apart
  exact ⟨final, trace, result.actual, result.returned, result.firstReturn,
    prove base s input final trace ⟨result, lengths.symm ▸ callSites_bound input,
      result.actual.preserves_reg, frame, result.actual.preserves_ambient⟩⟩

theorem equal : Equal requirements := by
  have termination : TerminationClaim := across (fun _ _ _ _ _ proof => proof.bound)
  exact {
    reference := across (fun _ _ _ _ _ proof => ⟨proof.completed.ok, proof.completed.output⟩)
    abi := across (fun _ _ _ _ _ proof => ⟨proof.completed.status, proof.completed.stack, proof.kept⟩)
    memorySafety := across (fun _ _ _ _ _ proof => ⟨proof.completed.dataTrace, proof.frame⟩)
    termination := termination
    concurrency := across (fun _ _ _ _ _ proof =>
      proof.completed.actual.schedule proof.completed.returned proof.completed.firstReturn)
    publicTrace := across (fun _ _ _ _ _ proof => ⟨proof.completed.instructionTrace, proof.completed.dataTrace⟩)
    disclosure := across (fun _ _ _ _ _ proof =>
      ⟨⟨proof.completed.ok, proof.completed.output⟩, proof.frame,
        ⟨proof.completed.instructionTrace, proof.completed.dataTrace⟩, proof.ambientKept⟩)
    timing := ⟨by decide +kernel, termination⟩
    effects := across (fun _ _ _ _ _ proof => proof.ambientKept) }

#print axioms equal

end Libp2p.VarintGet.ARM64
