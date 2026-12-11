import Proofs.ZeroX86_64Claims

namespace Libp2p.Zero.X86_64

open X86

private theorem Observed.run {base stop : Val} {s t : Cpu} {sites : List Site} {events}
    (observed : Observed base stop sites events s t) : Run base sites s t := by
  induction observed with
  | done => exact .refl _
  | next pc live _ fetch _ ih => exact .next (.exec pc live fetch) ih

theorem terminationClaim : TerminationClaim := by
  intro base s extent e
  obtain ⟨t, serial, abi, _, _, first, _⟩ := execution e
  exact ⟨t, serial, first, abi.1, callLength s⟩

set_option maxHeartbeats 2000000 in
theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s extent e
    obtain ⟨t, serial, _, result, reject, _⟩ := execution e
    exact ⟨t, serial, result, reject⟩
  abi := by
    intro base s extent e
    obtain ⟨t, serial, abi, _⟩ := execution e
    exact ⟨t, serial, abi⟩
  memorySafety := by
    intro base s extent e
    obtain ⟨t, serial, _, result, _, _, accesses⟩ := execution e
    refine ⟨t, serial, ?_, memoryFrame e result⟩
    intro a member
    change a ∈ dataLog (callSites (descriptor s)) s at member
    rw [accesses] at member
    exact dataBounds e member
  termination := terminationClaim
  concurrency := concurrencyClaim
  publicTrace := by
    intro base s t n m es et job input state stack
    obtain ⟨u, rs, _, _, _, _, ds⟩ := execution es
    obtain ⟨v, rt, _, _, _, _, dt⟩ := execution et
    have first : Run base (callSites (descriptor s)) s u := rs.run
    have second : Run base (callSites (descriptor t)) t v := rt.run
    have dst : destination s = destination t := by unfold destination; rw [state, job]
    rw [← job] at second dt
    unfold trace
    rw [← job]
    apply first.public second
    rw [ds, dt, input, dst, stack]
  disclosure := by
    intro base s extent e
    obtain ⟨t, serial, abi, result, _⟩ := execution e
    exact ⟨t, serial, result, abi.2.2.2.2⟩
  timing := ⟨by decide +kernel, terminationClaim⟩
  effects := by
    intro base s extent e
    obtain ⟨t, serial, abi, result, _⟩ := execution e
    exact ⟨t, serial, abi, memoryFrame e result⟩

#print axioms equal

end Libp2p.Zero.X86_64
