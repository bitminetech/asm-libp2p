import Requirements.SendsPartialARM64Equal
import Proofs.PartialFlagsARM64Equal
import Proofs.TopicAtARM64Equal

namespace Libp2p.SendsPartial.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (StepsN ambient)

theorem Retires.append {base s t u left right}
    (a : Retires base left s t) (b : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

private theorem flags_span (base : Addr) (i : PartialFlags.Input) {o}
    (member : o ∈ PartialFlags.ARM64.trace base i) : Span base 96 o.1 := by
  obtain ⟨n, path, rfl⟩ := List.mem_map.mp member
  refine ⟨4 * n, ?_, rfl⟩
  by_cases off : i.enabled = 0#64
  · simp [PartialFlags.ARM64.path, off] at path
    omega
  · cases cap : PartialFlags.negotiated i.capability <;>
      simp [PartialFlags.ARM64.path, off, cap] at path <;> omega

private theorem topic_span (base : Addr) (s : State) {o}
    (member : o ∈ TopicAt.ARM64.callTrace base s) : Span base 28 o.1 := by
  obtain ⟨n, path, rfl⟩ := List.mem_map.mp member
  refine ⟨4 * n, ?_, rfl⟩
  simp [TopicAt.ARM64.path] at path
  omega

private theorem lift_flags {base s t trace}
    (run : PartialFlags.ARM64.ObservedRun (flagsEntry base) s trace t)
    (inside : ∀ o ∈ trace, Span (flagsEntry base) 96 o.1) :
    Retires base (trace.map flagsAccess) s t := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (.flags (inside _ (by simp)) one)
      (ih fun o member => inside o (List.mem_cons_of_mem _ member))

private theorem lift_topic {base s t trace}
    (run : TopicAt.ARM64.Retires (TopicAt.ARM64.program (topicEntry base)) trace s t)
    (inside : ∀ o ∈ trace, Span (topicEntry base) 28 o.1) :
    Retires base (trace.map (topicAccess (topicEntry base))) s t := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (.topic (inside _ (by simp)) one)
      (ih fun o member => inside o (List.mem_cons_of_mem _ member))

private theorem flags_steps {base s t trace}
    (run : PartialFlags.ARM64.ObservedRun base s trace t) :
    StepsN (PartialFlags.ARM64.program base) trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | retire _ live fetched _ => exact .step (.exec live fetched) ih

private theorem topic_steps {base s t trace}
    (run : TopicAt.ARM64.Retires (TopicAt.ARM64.program base) trace s t) :
    StepsN (TopicAt.ARM64.program base) trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec live fetched _ _ => exact .step (.exec live fetched) ih

theorem call_flags {base : Addr} {s : State} {bytes : Nat}
    (entry : PartialFlags.ARM64.CallBoundary (flagsEntry base) s bytes) :
    ∃ t,
      Retires base ((PartialFlags.ARM64.trace (flagsEntry base) (PartialFlags.ARM64.input s)).map flagsAccess) s t ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧
      t.mem = s.mem.write64 (s.readReg64 x2) (PartialFlags.ARM64.result s) ∧
      t.trace = s.trace ∧ ambient t = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5] →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨abi, abiRun, pc, sp, running, registers⟩ := PartialFlags.ARM64.equal.abi _ _ _ entry
  obtain ⟨value, valueRun, zero, memory, amb⟩ := PartialFlags.ARM64.equal.disclosure _ _ _ entry
  obtain ⟨effects, effectsRun, trace, _⟩ := PartialFlags.ARM64.equal.effects _ _ _ entry
  obtain ⟨terminal, _, _, _, _, unique, _⟩ := PartialFlags.ARM64.equal.termination _ _ _ entry
  have same := (unique abi (flags_steps abiRun)).trans (unique value (flags_steps valueRun)).symm
  have effectSame := (unique effects (flags_steps effectsRun)).trans (unique value (flags_steps valueRun)).symm
  subst abi
  subst effects
  exact ⟨value, lift_flags valueRun (fun _ h => flags_span _ _ h), pc, sp, running,
    zero, memory, trace, amb, registers⟩

theorem call_topic {base : Addr} {s : State}
    (entry : TopicAt.ARM64.Entry (topicEntry base) s) :
    ∃ t, Retires base ((TopicAt.ARM64.callTrace (topicEntry base) s).map (topicAccess (topicEntry base))) s t ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧
      t.mem = TopicAt.ARM64.referenceMemory s ∧ t.trace = s.trace ∧ ambient t = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5] →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨abi, abiRun, pc, sp, running, registers⟩ := TopicAt.ARM64.equal.abi _ _ entry
  obtain ⟨value, valueRun, zero, memory, _⟩ := TopicAt.ARM64.equal.reference _ _ entry
  obtain ⟨effects, effectsRun, trace, amb⟩ := TopicAt.ARM64.equal.effects _ _ entry
  obtain ⟨terminal, _, _, _, unique, _⟩ := TopicAt.ARM64.equal.termination _ _ entry
  have steps {t} (run : TopicAt.ARM64.Run (topicEntry base) s t) :
      StepsN (TopicAt.ARM64.program (topicEntry base)) TopicAt.ARM64.path.length s t := by
    simpa only [TopicAt.ARM64.callTrace, List.length_map] using topic_steps run
  have same := (unique abi (steps abiRun)).trans (unique value (steps valueRun)).symm
  have effectSame := (unique effects (steps effectsRun)).trans (unique value (steps valueRun)).symm
  subst abi
  subst effects
  exact ⟨value, lift_topic valueRun (fun _ h => topic_span _ _ h), pc, sp, running,
    zero, memory, trace, amb, registers⟩

end Libp2p.SendsPartial.ARM64
