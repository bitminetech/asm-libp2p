import Requirements.MsIsX86_64Equal
import Proofs.MsIsX86_64Public

namespace Libp2p.MsIs.X86_64

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, run, output, status, _⟩ := serial entry
    exact ⟨t, run, status, output⟩
  abi := by
    intro base s entry
    obtain ⟨t, run, _, _, pc, live, stack, _⟩ := serial entry
    exact ⟨t, run, pc, stack, live, run.kept.1⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, run, _, _, _, _, _, memory⟩ := serial entry
    exact ⟨t, run, fun _ stack out => memory ▸ memoryFrame entry stack out,
      fun _ event _ access => traceGranted entry event access⟩
  termination := by
    intro base s entry
    obtain ⟨t, run, _, _, pc, _⟩ := serial entry
    exact ⟨t, run, pc, traceBound entry⟩
  concurrency := by
    intro base s entry slots count permits
    obtain ⟨t, run, output, status, pc, live, stack, _⟩ := serial entry
    obtain ⟨u, scheduled, agrees⟩ := run.schedule slots count permits
    exact ⟨t, u, run, ⟨status, output⟩, ⟨pc, stack, live, run.kept.1⟩, scheduled, agrees⟩
  publicTrace := fun _ _ _ es et inputs => publicTrace es et inputs
  disclosure := by
    intro base s entry
    obtain ⟨t, run, output, status, _, _, _, memory⟩ := serial entry
    exact ⟨t, run, ⟨status, output⟩,
      fun _ stack out => memory ▸ memoryFrame entry stack out, run.kept.2⟩
  timing := by
    refine ⟨by decide +kernel, ByteComparison.X86_64.equal.timing.1,
      ByteComparison.X86_64.equal.timing.2.1, ?_⟩
    intro base s entry
    obtain ⟨t, run, _, _, pc, _⟩ := serial entry
    exact ⟨t, run, pc, traceBound entry⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, _, _, _, live, _⟩ := serial entry
    exact ⟨t, run, live, run.kept.2⟩

#print axioms equal

end Libp2p.MsIs.X86_64
