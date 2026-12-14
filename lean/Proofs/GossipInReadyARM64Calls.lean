import Requirements.GossipInReadyARM64
import Proofs.StreamIndexARM64Equal
import Proofs.PeerAtARM64Equal

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (StepsN ambient)

theorem Retires.append {base s t u left right}
    (a : Retires base left s t) (b : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

private theorem stream_span (base : Addr) (s : State) {o}
    (member : o ∈ StreamIndex.ARM64.callTrace base s) : Span base 44 o.1 := by
  obtain ⟨n, path, rfl⟩ := List.mem_map.mp member
  refine ⟨4 * n, ?_, rfl⟩
  simp [StreamIndex.ARM64.path] at path
  omega

private theorem lift_stream {base s t trace}
    (run : StreamIndex.ARM64.Retires (StreamIndex.ARM64.program (streamEntry base)) trace s t)
    (inside : ∀ o ∈ trace, Span (streamEntry base) 44 o.1) :
    Retires base (trace.map (streamAccess (streamEntry base))) s t := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (.stream (inside _ (by simp)) one)
      (ih fun o member => inside o (List.mem_cons_of_mem _ member))

private theorem stream_steps {base s t trace}
    (run : StreamIndex.ARM64.Retires (StreamIndex.ARM64.program base) trace s t) :
    StepsN (StreamIndex.ARM64.program base) trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec live fetched _ _ => exact .step (.exec live fetched) ih

theorem call_stream {base : Addr} {s : State}
    (entry : StreamIndex.ARM64.Entry (streamEntry base) s) :
    ∃ t, Retires base ((StreamIndex.ARM64.callTrace (streamEntry base) s).map (streamAccess (streamEntry base))) s t ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧
      t.mem = StreamIndex.ARM64.referenceMemory s ∧ t.trace = s.trace ∧ ambient t = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5] →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨abi, abiRun, pc, sp, running, registers⟩ := StreamIndex.ARM64.equal.abi _ _ entry
  obtain ⟨value, valueRun, zero, memory, _⟩ := StreamIndex.ARM64.equal.reference _ _ entry
  obtain ⟨effects, effectsRun, trace, amb⟩ := StreamIndex.ARM64.equal.effects _ _ entry
  obtain ⟨terminal, _, _, _, unique, _⟩ := StreamIndex.ARM64.equal.termination _ _ entry
  have steps {t} (run : StreamIndex.ARM64.Run (streamEntry base) s t) :
      StepsN (StreamIndex.ARM64.program (streamEntry base)) StreamIndex.ARM64.path.length s t := by
    simpa only [StreamIndex.ARM64.callTrace, List.length_map] using stream_steps run
  have same := (unique abi (steps abiRun)).trans (unique value (steps valueRun)).symm
  have effectSame := (unique effects (steps effectsRun)).trans (unique value (steps valueRun)).symm
  subst abi
  subst effects
  exact ⟨value, lift_stream valueRun (fun _ h => stream_span _ _ h), pc, sp, running,
    zero, memory, trace, amb, registers⟩

private theorem peer_span (base : Addr) (s : State) {o}
    (member : o ∈ PeerAt.ARM64.callTrace base s) : Span base 28 o.1 := by
  obtain ⟨n, path, rfl⟩ := List.mem_map.mp member
  refine ⟨4 * n, ?_, rfl⟩
  simp [PeerAt.ARM64.path] at path
  omega

private theorem lift_peer {base s t trace}
    (run : PeerAt.ARM64.Retires (PeerAt.ARM64.program (peerEntry base)) trace s t)
    (inside : ∀ o ∈ trace, Span (peerEntry base) 28 o.1) :
    Retires base (trace.map (peerAccess (peerEntry base))) s t := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (.peer (inside _ (by simp)) one)
      (ih fun o member => inside o (List.mem_cons_of_mem _ member))

private theorem peer_steps {base s t trace}
    (run : PeerAt.ARM64.Retires (PeerAt.ARM64.program base) trace s t) :
    StepsN (PeerAt.ARM64.program base) trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec live fetched _ _ => exact .step (.exec live fetched) ih

theorem call_peer {base : Addr} {s : State}
    (entry : PeerAt.ARM64.Entry (peerEntry base) s) :
    ∃ t, Retires base ((PeerAt.ARM64.callTrace (peerEntry base) s).map (peerAccess (peerEntry base))) s t ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧
      t.mem = PeerAt.ARM64.referenceMemory s ∧ t.trace = s.trace ∧ ambient t = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5] →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨abi, abiRun, pc, sp, running, registers⟩ := PeerAt.ARM64.equal.abi _ _ entry
  obtain ⟨value, valueRun, zero, memory, _⟩ := PeerAt.ARM64.equal.reference _ _ entry
  obtain ⟨effects, effectsRun, trace, amb⟩ := PeerAt.ARM64.equal.effects _ _ entry
  obtain ⟨terminal, _, _, _, unique, _⟩ := PeerAt.ARM64.equal.termination _ _ entry
  have steps {t} (run : PeerAt.ARM64.Run (peerEntry base) s t) :
      StepsN (PeerAt.ARM64.program (peerEntry base)) PeerAt.ARM64.path.length s t := by
    simpa only [PeerAt.ARM64.callTrace, List.length_map] using peer_steps run
  have same := (unique abi (steps abiRun)).trans (unique value (steps valueRun)).symm
  have effectSame := (unique effects (steps effectsRun)).trans (unique value (steps valueRun)).symm
  subst abi
  subst effects
  exact ⟨value, lift_peer valueRun (fun _ h => peer_span _ _ h), pc, sp, running,
    zero, memory, trace, amb, registers⟩

end Libp2p.GossipInReady.ARM64
