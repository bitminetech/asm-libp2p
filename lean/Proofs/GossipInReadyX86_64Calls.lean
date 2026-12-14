import Requirements.GossipInReadyX86_64
import Proofs.StreamIndexX86_64Equal
import Proofs.PeerAtX86_64Equal

namespace Libp2p.GossipInReady.X86_64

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

private theorem stream_sites (base : Addr) (s : Cpu) {event : Event}
    (member : event ∈ StreamIndex.X86_64.callTrace base s) :
    Span base StreamIndex.X86_64.image.length event.1 := by
  unfold StreamIndex.X86_64.callTrace at member
  obtain ⟨j, path, projected⟩ := (List.mem_map (f := StreamIndex.X86_64.eventAt base
    s.regs.rsi (StreamIndex.X86_64.tableField s) s.regs.rdx s.regs.rsp)).mp member
  subst event
  have fits : j < 9 := by simp [StreamIndex.X86_64.path] at path; omega
  have covered : ∀ i : Fin 9, StreamIndex.X86_64.offsets[i.val]! <
      StreamIndex.X86_64.image.length := by decide +kernel
  exact ⟨StreamIndex.X86_64.offsets[j]!, covered ⟨j, fits⟩, rfl⟩

private theorem liftStream {rights base s t trace}
    (run : StreamIndex.X86_64.Retires (streamEntry base) trace s t)
    (inside : ∀ event ∈ trace, Span (streamEntry base) StreamIndex.X86_64.image.length event.1)
    (access : ∀ event ∈ trace, grant rights event)
    (code : ∀ j : Fin StreamIndex.X86_64.image.length,
      rights.execute (streamEntry base + BitVec.ofNat 64 j.val) 1) :
    Retires rights base trace s t := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.stream (inside _ List.mem_cons_self) (access _ List.mem_cons_self) code step)
      (ih (fun e h => inside e (List.mem_cons_of_mem _ h))
        (fun e h => access e (List.mem_cons_of_mem _ h)))

private theorem streamRuns {base s t trace}
    (run : StreamIndex.X86_64.Retires base trace s t) :
    StreamIndex.X86_64.Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next step _ ih =>
    cases step with
    | exec _ live fetched => exact .step live fetched ih

theorem callStream {rights base s}
    (entry : StreamIndex.X86_64.Entry (streamEntry base) s)
    (access : ∀ event ∈ StreamIndex.X86_64.callTrace (streamEntry base) s, grant rights event)
    (code : ∀ j : Fin StreamIndex.X86_64.image.length,
      rights.execute (streamEntry base + BitVec.ofNat 64 j.val) 1) :
    ∃ t, Retires rights base (StreamIndex.X86_64.callTrace (streamEntry base) s) s t ∧
      t.ms = none ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.mem = StreamIndex.X86_64.referenceMemory s ∧ ambient t = ambient s ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → t.regs.get r = s.regs.get r) := by
  obtain ⟨abi, abiRun, rip, sp, live, kept⟩ := StreamIndex.X86_64.equal.abi _ _ entry
  obtain ⟨mem, memRun, _, effect, _⟩ := StreamIndex.X86_64.equal.reference _ _ entry
  obtain ⟨effects, effectsRun, _, air⟩ := StreamIndex.X86_64.equal.effects _ _ entry
  obtain ⟨terminal, _, _, _, unique, _⟩ := StreamIndex.X86_64.equal.termination _ _ entry
  have steps {t} (run : StreamIndex.X86_64.Run (streamEntry base) s t) :
      StreamIndex.X86_64.Runs (streamEntry base) StreamIndex.X86_64.path.length s t := by
    simpa only [StreamIndex.X86_64.callTrace, List.length_map] using streamRuns run
  have sameAbi := (unique _ (steps abiRun)).trans (unique _ (steps memRun)).symm
  have sameEffects := (unique _ (steps effectsRun)).trans (unique _ (steps memRun)).symm
  subst abi
  subst effects
  exact ⟨mem, liftStream memRun (fun _ h => stream_sites _ _ h) access code, live, rip, sp, effect, air, kept⟩

private theorem peer_sites (base : Addr) (s : Cpu) {event : Event}
    (member : event ∈ PeerAt.X86_64.callTrace base s) :
    Span base PeerAt.X86_64.image.length event.1 := by
  unfold PeerAt.X86_64.callTrace at member
  obtain ⟨j, path, projected⟩ := (List.mem_map (f := PeerAt.X86_64.eventAt base
    s.regs.rsi (PeerAt.X86_64.tableField s) s.regs.rdx s.regs.rsp)).mp member
  subst event
  have fits : j < 5 := by simp [PeerAt.X86_64.path] at path; omega
  have covered : ∀ i : Fin 5, PeerAt.X86_64.offsets[i.val]! <
      PeerAt.X86_64.image.length := by decide +kernel
  exact ⟨PeerAt.X86_64.offsets[j]!, covered ⟨j, fits⟩, rfl⟩

private theorem liftPeer {rights base s t trace}
    (run : PeerAt.X86_64.Retires (peerEntry base) trace s t)
    (inside : ∀ event ∈ trace, Span (peerEntry base) PeerAt.X86_64.image.length event.1)
    (access : ∀ event ∈ trace, grant rights event)
    (code : ∀ j : Fin PeerAt.X86_64.image.length,
      rights.execute (peerEntry base + BitVec.ofNat 64 j.val) 1) :
    Retires rights base trace s t := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.peer (inside _ List.mem_cons_self) (access _ List.mem_cons_self) code step)
      (ih (fun e h => inside e (List.mem_cons_of_mem _ h))
        (fun e h => access e (List.mem_cons_of_mem _ h)))

private theorem peerRuns {base s t trace}
    (run : PeerAt.X86_64.Retires base trace s t) :
    PeerAt.X86_64.Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next step _ ih =>
    cases step with
    | exec _ live fetched => exact .step live fetched ih

theorem callPeer {rights base s}
    (entry : PeerAt.X86_64.Entry (peerEntry base) s)
    (access : ∀ event ∈ PeerAt.X86_64.callTrace (peerEntry base) s, grant rights event)
    (code : ∀ j : Fin PeerAt.X86_64.image.length,
      rights.execute (peerEntry base + BitVec.ofNat 64 j.val) 1) :
    ∃ t, Retires rights base (PeerAt.X86_64.callTrace (peerEntry base) s) s t ∧
      t.ms = none ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.mem = PeerAt.X86_64.referenceMemory s ∧ ambient t = ambient s ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → t.regs.get r = s.regs.get r) := by
  obtain ⟨abi, abiRun, rip, sp, live, kept⟩ := PeerAt.X86_64.equal.abi _ _ entry
  obtain ⟨mem, memRun, _, effect, _⟩ := PeerAt.X86_64.equal.reference _ _ entry
  obtain ⟨effects, effectsRun, _, air⟩ := PeerAt.X86_64.equal.effects _ _ entry
  obtain ⟨terminal, _, _, _, unique, _⟩ := PeerAt.X86_64.equal.termination _ _ entry
  have steps {t} (run : PeerAt.X86_64.Run (peerEntry base) s t) :
      PeerAt.X86_64.Runs (peerEntry base) PeerAt.X86_64.path.length s t := by
    simpa only [PeerAt.X86_64.callTrace, List.length_map] using peerRuns run
  have sameAbi := (unique _ (steps abiRun)).trans (unique _ (steps memRun)).symm
  have sameEffects := (unique _ (steps effectsRun)).trans (unique _ (steps memRun)).symm
  subst abi
  subst effects
  exact ⟨mem, liftPeer memRun (fun _ h => peer_sites _ _ h) access code, live, rip, sp, effect, air, kept⟩

end Libp2p.GossipInReady.X86_64
