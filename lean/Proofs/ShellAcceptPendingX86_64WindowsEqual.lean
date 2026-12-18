import Requirements.ShellAcceptPendingX86_64WindowsEqual
import Proofs.ShellAcceptPendingX86_64WindowsDecision
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : Cpu → Request → Prop)
      (proof : ∀ r b s q, Boundary r b s q → Linked r b s q → ServiceMap r b s q → extra s q) : Outcomes extra :=
    fun r b s q e linked service =>
      ⟨run e linked service,proof r b s q e linked service⟩
  have ref : ReferenceClaim := build _ (fun _ _ _ _ _ _ _ => selection _)
  have calls : Callees := ⟨ShellAddress.X86_64.equal .windows,ShellAcceptOne.X86_64.Windows.equal⟩
  have abi : ABIClaim := build _ (fun _ _ _ _ e _ _ => aligned e)
  have mem : MemoryClaim := build _ (fun _ _ _ _ e _ _ d => (accounting .windows e.valid d).1)
  have term : TerminationClaim := build _ (fun _ _ _ _ _ _ _ => limited _)
  have eff : EffectsClaim := build _ (fun _ _ _ _ e _ _ d => (accounting .windows e.valid d).2)
  have pub : PublicTraceClaim := build _ (fun _ _ _ _ _ _ _ => schedule _)
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellAcceptPending.X86_64.Windows
