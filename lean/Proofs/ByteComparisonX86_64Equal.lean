import Requirements.ByteComparisonX86_64Equal

namespace Libp2p.ByteComparison.X86_64

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, run, _, mem, status, _⟩ := traced_invocation entry
    exact ⟨t, run, mem, status⟩
  abi := by
    intro base s entry
    obtain ⟨t, run, abi, _⟩ := traced_invocation entry
    exact ⟨t, run, abi⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, run, _, mem, _, _⟩ := traced_invocation entry
    exact ⟨t, run, fun _ found _ seen => trace_bounds entry found seen,
      fun a stack out => mem ▸ output_frame entry (outcome s) (callsLeaf s) a stack out⟩
  termination := by
    intro base s entry
    obtain ⟨t, run, abi, _⟩ := traced_invocation entry
    exact ⟨t, run, abi.1, trace_count entry⟩
  concurrency := by
    intro base s entry slots size code data
    obtain ⟨t, run, abi, mem, status, _⟩ := traced_invocation entry
    obtain ⟨u, scheduled, result⟩ := run.schedule slots size code data
    exact ⟨t, u, run, abi, ⟨mem, status⟩, scheduled, result⟩
  publicTrace := fun _ _ _ es et same => trace_public es et same
  disclosure := by
    intro base s entry
    obtain ⟨t, run, abi, mem, status, clear⟩ := traced_invocation entry
    exact ⟨t, run, abi, ⟨mem, status⟩, clear⟩
  timing := ⟨by decide +kernel, ByteEquality.X86_64.equal.timing.1, by
    intro base s entry
    obtain ⟨t, run, abi, _⟩ := traced_invocation entry
    exact ⟨t, run, abi.1, trace_count entry⟩⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, abi, _⟩ := traced_invocation entry
    exact ⟨t, run, run.ambient, abi.2.1⟩

#print axioms equal

end Libp2p.ByteComparison.X86_64
