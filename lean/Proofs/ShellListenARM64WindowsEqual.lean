import Requirements.ShellListenARM64WindowsEqual
import Proofs.ShellListenContract
import Proofs.ShellListenARM64WindowsRun
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : State → Request → Prop)
      (proof : ∀ b s q, Boundary b s q → Grants s q → Linked b s q → ServiceMap b s q → extra s q) : Outcomes extra :=
    fun b s q e g linked service =>
      ⟨run e g linked service,proof b s q e g linked service⟩
  have ref : ReferenceClaim := build _ (fun _ _ _ e _ _ _ d => (accounting .windows e.valid d).2)
  have calls : Callees := ⟨ShellSockaddr.ARM64.equal .windows,⟨ShellAddress.ARM64.equal .windows,ShellSocket.ARM64.Windows.equal⟩⟩
  have abi : ABIClaim := build _ (fun _ _ _ e _ _ _ => aligned e)
  have mem : MemoryClaim := build _ (fun _ _ _ e _ _ _ d => (accounting .windows e.valid d).1)
  have term : TerminationClaim := build _ (fun _ _ _ _ _ _ _ => limited _)
  have eff : EffectsClaim := ref
  have pub : PublicTraceClaim := build _ (fun _ _ _ _ _ _ _ => schedule _)
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellListen.ARM64.Windows
