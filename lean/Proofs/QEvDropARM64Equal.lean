import Proofs.QEvDropARM64Schedule
import Proofs.QEvDropARM64ABI

namespace Libp2p.QEvDrop.ARM64

open Arm64
open VarintLength.ARM64 (ambient write8_perm)

private theorem prepared_perm (s : State) (records : Events) (accepted : Nat) (a : Addr) :
    (preparedMemory s records accepted).perm a = s.mem.perm a := by
  have fold (words : List (Addr × Nat)) (memory : Memory) :
      (words.foldl (fun m (v, i) => m.write64 (slot s (16 + 8 * i)) v) memory).perm a =
        memory.perm a := by
    induction words generalizing memory with
    | nil => rfl
    | cons word rest ih =>
      obtain ⟨value, index⟩ := word
      rw [List.foldl_cons, ih]
      simp only [Memory.write64, write8_perm]
  unfold preparedMemory writeJob
  rw [fold]
  simp only [updatedCount, savedMemory, Memory.write64, write8_perm]

theorem abi_claim : ABIClaim := by
  intro base s records accepted e
  obtain ⟨t, run, abi, _⟩ := serial_abi e
  exact ⟨t, run, abi⟩

theorem memory_claim : MemoryClaim := by
  intro base s records accepted e
  obtain ⟨t, run, reference⟩ := serial_reference e
  obtain ⟨other, executed, _, _, _, _, _, perms⟩ := full_serial e
  have same := executed.deterministic e.imagesApart run
  exact ⟨t, run, trace_allowed e, fun a => (same ▸ perms a).trans (prepared_perm s records accepted a), reference⟩

theorem disclosure_claim : DisclosureClaim := by
  intro base s records accepted e
  obtain ⟨t, run, reference⟩ := serial_reference e
  obtain ⟨other, executed, _, frame⟩ := serial_abi e
  have same := executed.deterministic e.imagesApart run
  exact ⟨t, run, reference, same ▸ frame⟩

theorem effects_claim : EffectsClaim := by
  intro base s records accepted e
  obtain ⟨t, run, _, frame⟩ := serial_abi e
  have projected := congrArg State.trace frame
  exact ⟨t, run, projected, frame⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨reference_claim, abi_claim, memory_claim, termination_claim, concurrency_claim, public_trace_claim,
    disclosure_claim, ⟨wrapper_timing, by decide +kernel, termination_claim⟩, effects_claim⟩

#print axioms equal

end Libp2p.QEvDrop.ARM64
