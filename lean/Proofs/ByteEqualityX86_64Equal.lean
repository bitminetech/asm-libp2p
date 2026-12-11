import Proofs.ByteEqualityX86_64Bounds
import Proofs.ByteEqualityX86_64Schedule

namespace Libp2p.ByteEquality.X86_64

open X86 Discv5.Baseline

theorem execution {base : Val} {s : Cpu} (entry : Entry base s) :
    ∃ t, Run base (callSites (descriptor s)) s t ∧ Serial base s t ∧ ABI s t ∧
      t.mem = resultMemory s ∧ t.regs.rax = expectedStatus s ∧
      ((descriptor s).toJob.Valid → t.regs.r8 = 0#64 ∧ t.regs.r9 = 0#64 ∧ clearedFlags t.flags) ∧
      dataLog (callSites (descriptor s)) s = callData s := by
  obtain ⟨t, run, pc, live, memory, status, stack, scratch, access⟩ :=
    call entry.imageLoaded entry.live entry.pc (entry.branchPC _) (entry.branchPC _) (entry.branchPC _)
      entry.codeApart entry.returnApart entry.returnCanonical
  obtain ⟨events, observed⟩ := run.observe pc entry.returnOutside
  have serial : Serial base s t := by
    unfold Serial trace
    rw [← observed.events]
    exact observed
  exact ⟨t, run, serial, ⟨pc, live, stack, run.saves, run.ambient⟩, memory, status, scratch, access⟩

private theorem log_length (sites : List Site) (s : Cpu) :
    (logEvents sites s).length = sites.length := by
  induction sites generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [logEvents, List.length_cons, ih]

private theorem repeat_length (n : Nat) :
    ((List.replicate n loopSites).flatten).length = 9 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.mul_succ]
    exact Nat.add_comm 9 _

private theorem trace_length (s : Cpu) :
    (trace s).length ≤ 29 + 9 * (descriptor s).count.toNat := by
  have front : (setupSites (descriptor s)).length ≤ 19 := by
    unfold setupSites
    repeat' split
    all_goals decide
  unfold trace
  rw [log_length]
  unfold callSites
  split
  · simp only [List.length_append, repeat_length]
    change (setupSites (descriptor s)).length + (9 * (descriptor s).count.toNat + 10) ≤ _
    omega
  · simp only [List.length_append]
    change (setupSites (descriptor s)).length + 2 ≤ _
    omega

private theorem terminates : TerminationClaim := by
  intro base s entry
  obtain ⟨t, run, serial, abi, _⟩ := execution entry
  refine ⟨t, serial, abi.1, ?_, trace_length s⟩
  unfold trace
  rw [log_length]
  exact firstReturn run entry.returnOutside

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, _, serial, _, memory, status, _, _⟩ := execution entry
    exact ⟨t, serial, memory, status⟩
  abi := by
    intro base s entry
    obtain ⟨t, _, serial, abi, _⟩ := execution entry
    exact ⟨t, serial, abi⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, _, serial, _, memory, _, _, data⟩ := execution entry
    refine ⟨t, serial, ?_, fun a outside => by rw [memory]; exact output_frame entry a outside⟩
    intro event seen a found
    apply data_bounds entry
    rw [← data]
    exact List.mem_flatMap.mpr ⟨event, seen, found⟩
  termination := terminates
  concurrency := by
    intro base s entry slots number code data
    obtain ⟨t, _, serial, abi, memory, status, _, _⟩ := execution entry
    obtain ⟨u, scheduled, related⟩ := Observed.schedule serial slots number code data
    exact ⟨t, u, serial, abi, memory, status, scheduled, related⟩
  publicTrace := by
    intro base s t leftEntry rightEntry sameJob job left right output stack
    obtain ⟨_, first, _, _, _, _, _, dataFirst⟩ := execution leftEntry
    obtain ⟨_, second, _, _, _, _, _, dataSecond⟩ := execution rightEntry
    rw [← sameJob] at second
    unfold trace
    rw [← sameJob]
    apply first.public second
    rw [dataFirst, show dataLog (callSites (descriptor s)) t = callData t from
      (congrArg (fun j => dataLog (callSites j) t) sameJob).trans dataSecond]
    simp only [callData, sameJob, job, left, right, output, stack]
  disclosure := by
    intro base s entry
    obtain ⟨t, _, serial, abi, memory, status, scratch, _⟩ := execution entry
    exact ⟨t, serial, abi, memory, status, scratch⟩
  timing := ⟨by decide +kernel, terminates⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, serial, abi, _⟩ := execution entry
    exact ⟨t, serial, run.ambient, abi.2.1⟩

#print axioms equal

end Libp2p.ByteEquality.X86_64
