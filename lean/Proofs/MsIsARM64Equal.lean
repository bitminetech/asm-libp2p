import Requirements.MsIsARM64Equal
import Proofs.MsIsARM64Public
import Proofs.ByteComparisonARM64Equal

namespace Libp2p.MsIs.ARM64

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, run, _, _, _, _, _, _, status, output⟩ := serial entry
    exact ⟨t, run, status, output⟩
  abi := by
    intro base s entry
    obtain ⟨t, run, pc, live, stack, fp, link, _⟩ := serial entry
    exact ⟨t, run, pc, live, stack, fp, link, run.stable⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, run, _, _, _, _, _, memory, _⟩ := serial entry
    exact ⟨t, run, fun _ stack out => memory ▸ memoryFrame entry stack out,
      fun _ event _ access => traceGranted entry event access⟩
  termination := by
    intro base s entry
    obtain ⟨t, run, pc, _⟩ := serial entry
    exact ⟨t, run, pc, traceBound entry⟩
  concurrency := by
    intro base s entry slots count permits
    obtain ⟨t, run, pc, live, stack, fp, link, _, status, output⟩ := serial entry
    exact ⟨t, run, ⟨pc, live, stack, fp, link, run.stable⟩, ⟨status, output⟩,
      run.schedule slots count permits⟩
  publicTrace := fun _ _ _ es et inputs => publicTrace es et inputs
  disclosure := by
    intro base s entry
    obtain ⟨t, run, _, _, _, _, _, memory, status, output⟩ := serial entry
    exact ⟨t, run, ⟨status, output⟩,
      fun _ stack out => memory ▸ memoryFrame entry stack out, run.stable.1⟩
  timing := by
    refine ⟨by decide +kernel, ByteComparison.ARM64.equal.timing.1,
      ByteComparison.ARM64.equal.timing.2.1, ?_⟩
    intro base s entry
    obtain ⟨t, run, pc, _⟩ := serial entry
    exact ⟨t, run, pc, traceBound entry⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, pc, live, stack, fp, link, memory, _⟩ := serial entry
    exact ⟨t, run, ⟨pc, live, stack, fp, link, run.stable⟩, fun a => memory ▸ memoryPerm a⟩

#print axioms equal

end Libp2p.MsIs.ARM64
