import Requirements.ByteComparisonARM64Equal

namespace Libp2p.ByteComparison.ARM64

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, run, _, _, mem, status⟩ := invocation_abi entry
    exact ⟨t, run, mem, status⟩
  abi := by
    intro base s entry
    obtain ⟨t, run, _, abi, _, _⟩ := invocation_abi entry
    exact ⟨t, run, abi⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, run, _, _, mem, _⟩ := invocation_abi entry
    exact ⟨t, run, fun _ found _ seen => trace_bounds entry found seen,
      fun a frame out => mem ▸ output_frame entry (outcome s) a frame out⟩
  termination := by
    intro base s entry
    obtain ⟨t, run, first, abi, _, _⟩ := invocation_abi entry
    exact ⟨t, run, first, abi.1, trace_count entry⟩
  concurrency := by
    intro base s entry slots size away
    obtain ⟨t, run, _, abi, mem, status⟩ := invocation_abi entry
    exact ⟨t, run, abi, ⟨mem, status⟩, run.path.schedule slots size away⟩
  publicTrace := fun _ _ _ es et same => invocation_public_trace es et same
  disclosure := by
    intro base s entry
    by_cases same : leftLength s = rightLength s
    · obtain ⟨t, run, ret, live, sp, fp, lr, mem, status, clear⟩ := equal_invocation entry same
      have wrapped : Serial base s t := by
        simpa only [Serial, invocationEvents, if_pos same, List.append_assoc] using run
      exact ⟨t, wrapped, ⟨ret, live, sp, fp, lr, run.stable⟩, ⟨mem, status⟩, fun _ => clear⟩
    · obtain ⟨t, run, _, abi, mem, status⟩ := invocation_abi entry
      exact ⟨t, run, abi, ⟨mem, status⟩, fun eq => False.elim (same eq)⟩
  timing := ⟨by decide +kernel, ByteEquality.ARM64.equal.timing.1, by
    intro base s entry
    obtain ⟨t, run, first, abi, _, _⟩ := invocation_abi entry
    exact ⟨t, run, first, abi.1, trace_count entry⟩⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, _, abi, mem, _⟩ := invocation_abi entry
    exact ⟨t, run, abi, fun a => mem ▸ output_permissions s (outcome s) a⟩

#print axioms equal

end Libp2p.ByteComparison.ARM64
