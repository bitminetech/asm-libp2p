import Requirements.SendsPartialX86_64Equal
import Proofs.PartialFlagsX86_64Equal
import Proofs.TopicAtX86_64Equal

namespace Libp2p.SendsPartial.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient)

set_option maxHeartbeats 800000

theorem Retires.append {rights base s t u left right}
    (a : Retires rights base left s t) (b : Retires rights base right t u) :
    Retires rights base (left ++ right) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

private theorem flags_sites (base : Addr) (s : Cpu) {event : VarintPut.X86_64.Observation}
    (member : event ∈ PartialFlags.X86_64.events base s) :
    Span base PartialFlags.X86_64.image.length event.pc := by
  unfold PartialFlags.X86_64.events PartialFlags.X86_64.trace at member
  obtain ⟨j, path, projected⟩ := (List.mem_map (f := PartialFlags.X86_64.projected base
    s.regs.rsp (PartialFlags.X86_64.input s))).mp member
  subst event
  have fits : j < 20 := by
    unfold PartialFlags.X86_64.path at path
    split at path <;> try split at path
    all_goals simp at path <;> omega
  have covered : ∀ i : Fin 20, PartialFlags.X86_64.offsets[i.val]! <
      PartialFlags.X86_64.image.length := by decide +kernel
  exact ⟨PartialFlags.X86_64.offsets[j]!, covered ⟨j, fits⟩, rfl⟩

private theorem liftFlags {rights base stop s t trace}
    (run : PartialFlags.X86_64.FirstReturn rights (flagsEntry base) stop s trace t)
    (inside : ∀ event ∈ trace, Span (flagsEntry base) PartialFlags.X86_64.image.length event.pc) :
    Retires rights base (trace.map flagsAccess) s t := by
  induction run with
  | done => exact .done _
  | next i _ live found access code _ ih =>
    exact .next (.flags i live (inside _ List.mem_cons_self) found access code)
      (ih fun e h => inside e (List.mem_cons_of_mem _ h))

theorem callFlags {rights base s bytes}
    (e : PartialFlags.X86_64.Boundary rights (flagsEntry base) s bytes) :
    ∃ t, Retires rights base ((PartialFlags.X86_64.events (flagsEntry base) s).map flagsAccess) s t ∧
      t.ms = none ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      PartialFlags.X86_64.Preserved s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (PartialFlags.X86_64.answer s) := by
  obtain ⟨abi, abiRun, live, rip, sp, kept⟩ := PartialFlags.X86_64.equal.abi _ _ _ _ e
  obtain ⟨mem, memRun, _, effect⟩ := PartialFlags.X86_64.equal.disclosure _ _ _ _ e
  obtain ⟨terminal, _, _, unique, _⟩ := PartialFlags.X86_64.equal.termination _ _ _ _ e
  have same := (unique _ _ abiRun).1.trans (unique _ _ memRun).1.symm
  subst abi
  exact ⟨mem, liftFlags memRun (fun _ h => flags_sites _ _ h), live, rip, sp, kept, effect⟩

private theorem topic_sites (base : Addr) (s : Cpu) {event : Event}
    (member : event ∈ TopicAt.X86_64.callTrace base s) :
    Span base TopicAt.X86_64.image.length event.1 := by
  unfold TopicAt.X86_64.callTrace at member
  obtain ⟨j, path, projected⟩ := (List.mem_map (f := TopicAt.X86_64.eventAt base
    s.regs.rsi (TopicAt.X86_64.tableField s) s.regs.rdx s.regs.rsp)).mp member
  subst event
  have fits : j < 5 := by simp [TopicAt.X86_64.path] at path; omega
  have covered : ∀ i : Fin 5, TopicAt.X86_64.offsets[i.val]! <
      TopicAt.X86_64.image.length := by decide +kernel
  exact ⟨TopicAt.X86_64.offsets[j]!, covered ⟨j, fits⟩, rfl⟩

private theorem liftTopic {rights base s t trace}
    (run : TopicAt.X86_64.Retires (topicEntry base) trace s t)
    (inside : ∀ event ∈ trace, Span (topicEntry base) TopicAt.X86_64.image.length event.1)
    (access : ∀ event ∈ trace, grant rights event)
    (code : ∀ j : Fin TopicAt.X86_64.image.length,
      rights.execute (topicEntry base + BitVec.ofNat 64 j.val) 1) :
    Retires rights base trace s t := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.topic (inside _ List.mem_cons_self) (access _ List.mem_cons_self) code step)
      (ih (fun e h => inside e (List.mem_cons_of_mem _ h))
        (fun e h => access e (List.mem_cons_of_mem _ h)))

private theorem topicRuns {base s t trace}
    (run : TopicAt.X86_64.Retires base trace s t) :
    TopicAt.X86_64.Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next step _ ih =>
    cases step with
    | exec _ live fetched => exact .step live fetched ih

theorem callTopic {rights base s}
    (entry : TopicAt.X86_64.Entry (topicEntry base) s)
    (access : ∀ event ∈ TopicAt.X86_64.callTrace (topicEntry base) s, grant rights event)
    (code : ∀ j : Fin TopicAt.X86_64.image.length,
      rights.execute (topicEntry base + BitVec.ofNat 64 j.val) 1) :
    ∃ t, Retires rights base (TopicAt.X86_64.callTrace (topicEntry base) s) s t ∧
      t.ms = none ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.mem = TopicAt.X86_64.referenceMemory s ∧ ambient t = ambient s ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → t.regs.get r = s.regs.get r) := by
  obtain ⟨abi, abiRun, rip, sp, live, kept⟩ := TopicAt.X86_64.equal.abi _ _ entry
  obtain ⟨mem, memRun, _, effect, _⟩ := TopicAt.X86_64.equal.reference _ _ entry
  obtain ⟨effects, effectsRun, _, air⟩ := TopicAt.X86_64.equal.effects _ _ entry
  obtain ⟨terminal, _, _, _, unique, _⟩ := TopicAt.X86_64.equal.termination _ _ entry
  have steps {t} (run : TopicAt.X86_64.Run (topicEntry base) s t) :
      TopicAt.X86_64.Runs (topicEntry base) TopicAt.X86_64.path.length s t := by
    simpa only [TopicAt.X86_64.callTrace, List.length_map] using topicRuns run
  have sameAbi := (unique _ (steps abiRun)).trans (unique _ (steps memRun)).symm
  have sameEffects := (unique _ (steps effectsRun)).trans (unique _ (steps memRun)).symm
  subst abi
  subst effects
  exact ⟨mem, liftTopic memRun (fun _ h => topic_sites _ _ h) access code, live, rip, sp, effect, air, kept⟩

end Libp2p.SendsPartial.X86_64
