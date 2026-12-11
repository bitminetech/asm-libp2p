import Proofs.ByteEqualityARM64Frame

namespace Libp2p.ByteEquality.ARM64

open Arm64 Discv5.Baseline
open Libp2p.VarintLength.ARM64 (write64_outside write8_perm)

private theorem loop_length (base left right : Address) (i n : Nat) :
    (repeatEvents base left right i n).length = 7 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [repeatEvents, List.length_append, ih, Nat.mul_succ]
    exact Nat.add_comm 7 _

private theorem trace_length (base : Address) (s : State) :
    (trace base s).length ≤ 28 + 7 * (descriptor s).count.toNat := by
  have front : (setupSites (descriptor s)).length ≤ 18 := by
    unfold setupSites
    repeat' split
    all_goals decide
  unfold trace callEvents
  split
  · simp only [List.length_append, List.length_map, loop_length]
    change (setupSites (descriptor s)).length + (7 * (descriptor s).count.toNat + 10) ≤ _
    omega
  · simp only [List.length_append, List.length_map]
    change (setupSites (descriptor s)).length + 2 ≤ _
    omega

private theorem memory_frame {base : Address} {s : State} (entry : Entry base s)
    (a : Address) (outside : ¬ (resultRegion s).Contains a) :
    (resultMemory s).read8 a = s.mem.read8 a := by
  unfold resultMemory
  split
  · rfl
  · simp only [Memory.read8]
    rw [write64_outside]
    intro i hit
    apply outside
    change (s.readReg64 .x3).toNat ≤ a.toNat ∧ a.toNat < (s.readReg64 .x3).toNat + 8
    have fit := entry.outputFit
    change (s.readReg64 .x3).toNat + 8 ≤ 2 ^ 64 at fit
    have normalized : (s.readReg64 .x3 + BitVec.ofNat 64 i.val).toNat =
        (s.readReg64 .x3).toNat + i.val := by
      have hi := i.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    have address : a = s.readReg64 .x3 + BitVec.ofNat 64 i.val := by
      first | exact hit | exact hit.symm
    rw [address, normalized]
    have hi := i.isLt
    omega

private theorem memory_perms (s : State) (a : Address) : (resultMemory s).perm a = s.mem.perm a := by
  unfold resultMemory
  split
  · rfl
  · simp only [Memory.write64, write8_perm]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, run, _, _, memory, status, _⟩ := call entry
    exact ⟨t, run, memory, status⟩
  abi := by
    intro base s entry
    obtain ⟨t, run, ret, live, _⟩ := call entry
    exact ⟨t, run, ret, live, Run.preserves run⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, run, _, _, memory, _⟩ := call entry
    exact ⟨t, run, fun _ found _ seen => trace_bounds entry found seen,
      fun a outside => by rw [memory]; exact memory_frame entry a outside⟩
  termination := by
    intro base s entry
    obtain ⟨t, run, pc, stop, _⟩ := firstReturn entry
    exact ⟨t, run, stop, pc, trace_length base s⟩
  concurrency := by
    intro base s entry slots size away
    obtain ⟨t, run, scheduled, pc, live, mem, status⟩ := call_schedule entry slots size away
    exact ⟨t, run, ⟨pc, live, Run.preserves run⟩, mem, status, scheduled⟩
  publicTrace := publicTrace
  disclosure := by
    intro base s entry
    obtain ⟨t, run, _, _, memory, status, clear⟩ := call entry
    exact ⟨t, run, Run.preserves run, memory, status, clear⟩
  timing := ⟨by decide +kernel, by
    intro base s entry
    obtain ⟨t, run, pc, stop, _⟩ := firstReturn entry
    exact ⟨t, run, stop, pc, trace_length base s⟩⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, _, _, memory, _⟩ := call entry
    exact ⟨t, run, Run.preserves run, fun a => by rw [memory, memory_perms]⟩

#print axioms equal

end Libp2p.ByteEquality.ARM64
