import Requirements.ShellUdpReadARM64WindowsEqual
import Proofs.ShellUdpReadARM64WindowsWalk
namespace Libp2p.ShellUdpRead.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : State → Request → Service → Prop)
      (proof : ∀ b s q read, Boundary b s q → Linked b s q → Permitted read → extra s q read) : Outcomes extra :=
    fun b s q read e linked legal =>
      ⟨run e linked legal,proof b s q read e linked legal⟩
  have ref : ReferenceClaim := build _ (fun _ _ _ _ e _ legal => (accounting .windows e.valid legal).1)
  have calls : Callees := ShellAddress.ARM64.equal .windows
  have abi : ABIClaim := build _ (fun _ _ _ _ e _ _ => aligned e)
  have mem : MemoryClaim := build _ (fun _ _ _ _ e _ legal => (accounting .windows e.valid legal).2)
  have term : TerminationClaim := by
    apply build
    intro b s q read e _ legal
    exact (accounting .windows e.valid legal).2.2.2.2.2.2.2
  have eff : EffectsClaim := by
    apply build
    intro b s q read _ _ _ short
    unfold reference
    cases q.room / 64 <;> simp [collect,short]
  have pub : PublicTraceClaim :=
    build _ (fun _ _ _ _ _ _ _ _ pub => sameSchedule .windows _ pub)
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellUdpRead.ARM64.Windows
