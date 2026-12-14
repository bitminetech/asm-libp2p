import Proofs.OutDropX86_64Effects

namespace Libp2p.OutDrop.X86_64

open X86

theorem resultSuffix {s t : Cpu} (result : Result s t)
    (valid : accepts (length s) (count s)) :
    sequence (fun i => UInt8.ofBitVec (t.mem.read (state s + 8#64 + BitVec.ofNat 64 i)))
        (remaining (length s) (count s)) =
      (sequence (bytes s) (length s)).drop (count s) := by
  rw [← exact_suffix (bytes s) valid]
  unfold sequence
  apply List.map_congr_left
  intro i inside
  have lengthBound : remaining (length s) (count s) ≤ capacity := by
    rw [remaining, if_pos (show count s ≤ length s ∧ length s ≤ capacity from valid)]
    exact Nat.le_trans (Nat.sub_le _ _) valid.2
  exact result.2.2 ⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp inside) lengthBound⟩

theorem referenceClaim : ReferenceClaim := by
  intro base s e
  obtain ⟨t, run, result, _⟩ := serial e
  exact ⟨t, run, result, resultSuffix result⟩

theorem abiClaim : ABIClaim := by
  intro base s e
  obtain ⟨t, run, _, abi, _⟩ := serial e
  exact ⟨t, run, abi⟩

theorem memoryClaim : MemoryClaim := by
  intro base s e
  obtain ⟨t, run, _, _, outside⟩ := serial e
  exact ⟨t, run, allAccess e, outside⟩

theorem disclosureClaim : DisclosureClaim := by
  intro base s e
  obtain ⟨t, run, result, abi, _⟩ := serial e
  exact ⟨t, run, result, abi⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨referenceClaim, abiClaim, memoryClaim, terminationClaim, concurrencyClaim,
   publicTraceClaim, disclosureClaim, timingClaim, effectsClaim⟩

end Libp2p.OutDrop.X86_64
