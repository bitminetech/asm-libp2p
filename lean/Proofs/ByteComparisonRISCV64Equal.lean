import Requirements.ByteComparisonRISCV64Equal

namespace Libp2p.ByteComparison.RISCV64

open Discv5.Baseline
open Libp2p.Copy.RISCV64 (applyPeers applyPeers_regs)

private theorem termination : TerminationClaim := by
  intro p base job left right out sp ra inputs s e
  obtain ⟨u, run, abi, _⟩ := certifiedInvocation e
  exact ⟨u, run.observed, abi.1, traceLength _ _ _ _ _ _ _⟩

private theorem stablePeers {p base regions}
    (s : Machine) (peers : List Peer) (safe : SafeBatch p base regions peers) :
    Stable p s (applyPeers s peers) := by
  induction peers generalizing s with
  | nil => exact Stable.refl p s
  | cons first rest ih =>
    rw [Libp2p.Copy.RISCV64.applyPeers_cons]
    exact ((Stable.refl p s).peer first (safe first (by simp)).ordinary).trans
      (ih _ (fun peer included => safe peer (by simp [included])))

theorem equal : Equal requirements := by
  constructor
  · intro p base job left right out sp ra inputs s e
    obtain ⟨u, run, _, _, result, _, _⟩ := certifiedInvocation e
    exact ⟨u, run.observed, result⟩
  · intro p base job left right out sp ra inputs s e
    obtain ⟨u, run, abi, _⟩ := certifiedInvocation e
    exact ⟨u, run.observed, abi⟩
  · intro p base job left right out sp ra inputs s e
    obtain ⟨u, run, _, frame, _, _, bounds⟩ := certifiedInvocation e
    exact ⟨u, run.observed, frame, bounds⟩
  · exact termination
  · intro p base job left right out sp ra inputs s e events groups size safe
    obtain ⟨u, run, abi, _, result, _, _⟩ := certifiedInvocation e
    refine ⟨u, run.observed, result, ?_, scheduleInvocation run groups size safe⟩
    refine ⟨?_, ?_, ?_, abi.2.2.2.trans (stablePeers _ _ safe)⟩
    · rw [applyPeers_regs]; exact abi.1
    · rw [applyPeers_regs]; exact abi.2.1
    · rw [applyPeers_regs]; exact abi.2.2.1
  · intro p base job left right out sp ra inputs s t e f same
    obtain ⟨u, run, _⟩ := certifiedInvocation e
    obtain ⟨v, run', _⟩ := certifiedInvocation f
    exact ⟨u, v, _, run.observed, by simpa only [same] using run'.observed⟩
  · intro p base job left right out sp ra inputs s e
    obtain ⟨u, run, abi, _, result, cleared, _⟩ := certifiedInvocation e
    exact ⟨u, run.observed, abi, result, cleared⟩
  · exact ⟨by decide +kernel, by decide +kernel, termination⟩
  · intro p base job left right out sp ra inputs s e
    obtain ⟨u, run, abi, frame, _⟩ := certifiedInvocation e
    exact ⟨u, run.observed, abi, frame⟩

#print axioms equal

end Libp2p.ByteComparison.RISCV64
