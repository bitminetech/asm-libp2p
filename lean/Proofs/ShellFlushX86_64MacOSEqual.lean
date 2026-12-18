import Requirements.ShellFlushX86_64MacOSEqual
import Proofs.ShellFlushX86_64MacOSDispatch
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem equal : Discv5.Baseline.Equal requirements := by
  have build (extra : Cpu → ShellConnEvent.Request → ShellDrop.Lease → Service → Prop)
      (proof : ∀ r τ b s q l send, Boundary r τ b s q l → Linked r τ b s q l →
        Permitted 35 (used s) send → extra s q l send) : Outcomes extra :=
    fun r τ b s q l send e linked legal =>
      ⟨run e linked send legal,proof r τ b s q l send e linked legal⟩
  have ref : ReferenceClaim :=
    build _ (fun _ _ _ _ _ _ _ e _ legal => (accounting e.valid legal).1)
  have calls : Callees := ⟨ShellMove.X86_64.equal,ShellConnEvent.X86_64.equal,ShellDrop.X86_64.MacOS.equal⟩
  have abi : ABIClaim := build _ (fun _ _ _ _ _ _ _ e _ _ => aligned e)
  have mem : MemoryClaim :=
    build _ (fun _ _ _ _ _ _ _ e _ legal => (accounting e.valid legal).2.2.2.2)
  have term : TerminationClaim := by
    apply build
    intro r τ b s q l send e _ legal
    have ok := accounting e.valid legal
    exact ⟨ok.2.2.1,ok.2.1,e.limit⟩
  have eff : EffectsClaim := by
    apply build
    intro r τ b s q l send e _ legal
    exact rollback _ _ _ _ _ _ _ _ _
  have pub : PublicTraceClaim := by
    apply build
    intro r τ b s q l send e _ legal t a count room
    simp only [plan,reference,count,room,eq_self,and_self]
  exact ⟨⟨ref,calls⟩,abi,mem,term,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellFlush.X86_64.MacOS
