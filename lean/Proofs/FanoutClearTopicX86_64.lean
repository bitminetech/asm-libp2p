import Proofs.FanoutClearTopicX86_64Trace

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span)

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private theorem traceLength (base : Val) (s : Cpu) :
    (fullTrace base s).length ≤ 19 + 28*(input s).peers := by
  have row (n : Nat) : (iteration base s n).length ≤ 28 := by
    cases hit : member ((input s).flags n) <;> simp [iteration, nestedTrace, PeerTopicAt.X86_64.path, hit]
  have loops (ns : List Nat) : (ns.flatMap (iteration base s)).length ≤ 28 * ns.length := by
    induction ns with
    | nil => simp
    | cons n tail ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := row n
      omega
  have limit := loops (List.range (input s).peers)
  simp only [List.length_range] at limit
  simp only [fullTrace, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega


private theorem referenceProof : ReferenceClaim := by
  intro base s e
  obtain ⟨u, run, _, _, status, _, _, _, _, _, count, mem⟩ := completeExecution e
  exact ⟨u,run,status,count,mem⟩

private theorem abiProof : ABIClaim := by
  intro base s e
  obtain ⟨u, run, pc, live, _, sp, rbx, rbp, r12, r13, _, _⟩ := completeExecution e
  have quiet := run.quiet.2
  simp only [quietRegisters, List.cons.injEq, and_true] at quiet
  obtain ⟨r8,r9,r10,r11,r14,r15⟩ := quiet
  refine ⟨u,run,pc,live,sp,?_⟩
  intro r outside
  cases r <;> simp_all [Regs.get]

private theorem memorySafetyProof : MemoryClaim := by
  intro base s e
  obtain ⟨u, run, _, _, _, _, _, _, _, _, _, memory⟩ := completeExecution e
  refine ⟨u,run,fun _ seen _ _ _ used j => traceData e seen used ⟨j.val,j.isLt,rfl⟩,?_⟩
  intro a away untouched
  rw [memory a away]
  have baseByte : Span a 1 a := ⟨0,by decide,by simp⟩
  exact words_agree _ _ (fun w seen b byte affected => by
    obtain ⟨i, small, loc⟩ := byte
    have zero : i = 0 := by omega
    have eq : b = a := by simpa [zero] using loc
    exact untouched w seen (eq ▸ affected)) a baseByte

private theorem terminationProof : TerminationClaim := by
  intro base s e
  obtain ⟨u, run, pc, _⟩ := completeExecution e
  refine ⟨u,run,pc,?_,fun _ other => other.unique e run⟩
  intro event retired equal
  rcases traceCode retired with code | leaf
  · exact e.returnOutside.1 (equal ▸ code)
  · exact e.returnOutside.2 (equal ▸ leaf)

private theorem publicTraceProof : PublicTraceClaim := by
  intro base s t e f shared
  obtain ⟨u, run, _⟩ := completeExecution e
  obtain ⟨v, comparison, _⟩ := completeExecution f
  exact ⟨u,v,run,comparison,traceAgreement base shared⟩

private theorem disclosureProof : DisclosureClaim := by
  intro base s e
  obtain ⟨u, run, _, _, status, _, _, _, _, _, _, memory⟩ := completeExecution e
  exact ⟨u,run,memory,status,run.quiet.1⟩

private theorem timingProof : TimingClaim := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro base s e
  obtain ⟨u, run, _⟩ := completeExecution e
  exact ⟨u,run,traceLength base s⟩

private theorem effectsProof : EffectsClaim := by
  intro base s e
  obtain ⟨u, run, _, _⟩ := completeExecution e
  exact ⟨u,run,run.quiet.1⟩

theorem equal : Discv5.Baseline.Equal requirements where
  reference := referenceProof
  abi := abiProof
  memorySafety := memorySafetyProof
  termination := terminationProof
  publicTrace := publicTraceProof
  disclosure := disclosureProof
  timing := timingProof
  effects := effectsProof
  concurrency := concurrency

end Libp2p.FanoutClearTopic.X86_64
