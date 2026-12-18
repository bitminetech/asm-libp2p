import Requirements.ShellFlushARM64WindowsEqual
import Proofs.ShellFlushARM64WindowsDispatch
namespace Libp2p.ShellFlush.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : State → ShellConnEvent.Request → ShellDrop.Lease → Service → Prop)
      (proof : ∀ b s q l send, Boundary b s q l → Linked b s q l →
        Permitted 10035 (used s) send → extra s q l send) : Outcomes extra :=
    fun b s q l send e linked legal =>
      ⟨run e linked send legal,proof b s q l send e linked legal⟩
  have ref : ReferenceClaim :=
    build _ (fun _ _ _ _ _ e _ legal => (accounting e.valid legal).1)
  have calls : Callees := ⟨ShellMove.ARM64.equal,ShellConnEvent.ARM64.equal,ShellDrop.ARM64.Windows.equal⟩
  have abi : ABIClaim := build _ (fun _ _ _ _ _ e _ _ => aligned e)
  have mem : MemoryClaim :=
    build _ (fun _ _ _ _ _ e _ legal => (accounting e.valid legal).2.2.2.2)
  have term : TerminationClaim := by
    apply build
    intro b s q l send e _ legal
    have ok := accounting e.valid legal
    exact ⟨ok.2.2.1,ok.2.1,e.limit⟩
  have eff : EffectsClaim := by
    apply build
    intro b s q l send e _ legal
    exact rollback _ _ _ _ _ _ _ _ _
  have pub : PublicTraceClaim := by
    apply build
    intro b s q l send e _ legal t a count room
    simp only [plan,reference,count,room,eq_self,and_self]
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellFlush.ARM64.Windows
