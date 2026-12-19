import Requirements.CheckEventRISCV64Equal
import Proofs.CheckEventRISCV64Complete

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


theorem publicTrace : PublicTraceClaim := by
  intro c p p' s t e f
  obtain ⟨xs,u,left,_⟩ := verified e
  obtain ⟨ys,v,right,_⟩ := verified f
  cases left.1.unique (halt _ _) right.1
  exact ⟨xs,u,v,left,right⟩

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

theorem equal : Discv5.Baseline.Equal requirements := by
  have value : ReferenceClaim := by
    intro c p s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.1⟩
  have abi : ABIClaim := by
    intro c p s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.2.1⟩
  have memory : MemoryClaim := by
    refine ⟨CheckAddr.RISCV64.equal,?_⟩
    intro c p s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.2.2⟩
  have term : TerminationClaim := by
    intro c p s e
    obtain ⟨xs,u,run,_⟩ := verified e
    exact ⟨xs,u,run,bounded run,fun _ _ other => other.unique run⟩
  have disclosure : DisclosureClaim := by
    refine ⟨?_,publicTrace⟩
    intro c p s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good.1,good.2.2⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨xs,u,run,good⟩ := verified e
    exact ⟨xs,u,run,good⟩
  exact ⟨value,abi,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,CheckAddr.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.CheckEvent.RISCV64
