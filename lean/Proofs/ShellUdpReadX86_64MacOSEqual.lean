import Requirements.ShellUdpReadX86_64MacOSEqual
import Proofs.ShellUdpReadX86_64MacOSWalk
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : Request}


theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : Cpu → Request → Service → Prop)
      (proof : ∀ r τ b s q read, Boundary r τ b s q → Linked r τ b s q → Permitted read → extra s q read) : Outcomes extra :=
    fun r τ b s q read e linked legal =>
      ⟨run e linked legal,proof r τ b s q read e linked legal⟩
  have ref : ReferenceClaim := build _ (fun _ _ _ _ _ _ e _ legal => (accounting .macos e.valid legal).1)
  have calls : Callees := ShellAddress.X86_64.equal .macos
  have abi : ABIClaim := build _ (fun _ _ _ _ _ _ e _ _ => aligned e)
  have mem : MemoryClaim := build _ (fun _ _ _ _ _ _ e _ legal => (accounting .macos e.valid legal).2)
  have term : TerminationClaim := by
    apply build
    intro r τ b s q read e _ legal
    exact (accounting .macos e.valid legal).2.2.2.2.2.2.2
  have eff : EffectsClaim := by
    apply build
    intro r τ b s q read _ _ _ short
    unfold reference
    cases q.room / 64 <;> simp [collect,short]
  have pub : PublicTraceClaim :=
    build _ (fun _ _ _ _ _ _ _ _ _ _ pub => sameSchedule .macos _ pub)
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellUdpRead.X86_64.MacOS
