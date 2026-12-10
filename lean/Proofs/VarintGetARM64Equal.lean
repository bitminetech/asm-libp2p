import Proofs.VarintGetARM64Execution

namespace Libp2p.VarintGet.ARM64

open Arm64

theorem equal (base : Word) (s : State) (input : List UInt8) (call : CallInput base s input) :
    ∃ final trace, CallResult base s final input trace ∧
      trace.length ≤ 122 ∧
      (∀ reg, PreservedReg reg → final.readReg64 reg = s.readReg64 reg) ∧
      (∀ address, (∀ index < 16, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 index) →
        final.mem.cells address = s.mem.cells address) ∧
      (∀ slots : List (List PeerWrite), slots.length = trace.length →
        (∀ write ∈ slots.flatten, ∀ event ∈ trace, Avoids write.1 event) →
        ScheduledReturn (program base) (s.readReg64 .lr) s trace (patches final slots.flatten)) := by
  obtain ⟨final, trace, result⟩ := execute_call base s input call
  have lengths := congrArg List.length result.instructionTrace
  simp only [List.length_map] at lengths
  refine ⟨final, trace, result, lengths.symm ▸ callSites_bound input, result.actual.preserves_reg,
    ?_, ?_⟩
  · intro address apart
    rw [result.output]
    exact resultMemory_frame s input address apart
  · intro slots size avoid
    exact result.actual.schedule result.returned result.firstReturn slots size avoid

#print axioms equal

end Libp2p.VarintGet.ARM64
