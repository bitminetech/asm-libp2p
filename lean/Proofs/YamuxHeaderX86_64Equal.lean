import Requirements.YamuxHeaderX86_64Equal
import Proofs.YamuxHeaderX86_64Timing

set_option linter.unusedSimpArgs false

namespace Libp2p.YamuxHeader.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ReadEq Preserved ambient applyStateWrites)

private theorem witness {permissions : Permissions} {base : Val} {s : Cpu}
    (entry : Entry permissions base s) : Run base s (executeCall s) := by
  have steps := live_prefix entry.running entry.pc entry.loaded entry.codeApart 14 (by decide)
  have observed := indexed_run_prefix entry.running entry.pc entry.loaded entry.codeApart 14 (by decide)
  rw [executePrefix_complete] at steps observed
  exact ⟨steps, observed⟩

private theorem read_footprint (s : Cpu) :
    ∀ events ∈ dataTrace s, ∀ p n, (false, p, n) ∈ events →
      n = 8 ∧ (p ∈ inputAddresses s ∨ p = s.regs.rsp) := by
  intro events member p n observed
  obtain ⟨k, finite, rfl⟩ := List.mem_map.mp member
  have bound : k < 14 := List.mem_range.mp finite
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [expectedDataAccess] at observed
  all_goals obtain ⟨rfl, rfl⟩ := observed
  all_goals simp [inputAddresses]

private theorem write_footprint (s : Cpu) :
    ∀ events ∈ dataTrace s, ∀ p n, (true, p, n) ∈ events →
      ∃ offset : Nat, p = s.regs.r8 + BitVec.ofNat 64 offset ∧ offset + n ≤ 12 := by
  intro events member p n observed
  obtain ⟨k, finite, rfl⟩ := List.mem_map.mp member
  have bound : k < 14 := List.mem_range.mp finite
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [expectedDataAccess] at observed
  all_goals obtain ⟨rfl, rfl⟩ := observed
  · exact ⟨0, by simp, by decide⟩
  · exact ⟨1, rfl, by decide⟩
  · exact ⟨2, rfl, by decide⟩
  · exact ⟨4, rfl, by decide⟩
  · exact ⟨8, rfl, by decide⟩

private theorem modeled_return {permissions : Permissions} {base : Val} {s : Cpu}
    (entry : Entry permissions base s) :
    canonical ((outputMemory s).readSize .q s.regs.rsp) = true := by
  rw [outputMemory_return_address s entry.running entry.stackApart]
  exact entry.returnTarget

private theorem result (s : Cpu) (running : s.ms = none)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    (executeCall s).regs.rax = 0 ∧ (executeCall s).regs.rsp = s.regs.rsp + 8 ∧
    (executeCall s).rip = s.mem.readSize .q s.regs.rsp ∧ (executeCall s).ms = none ∧
    (executeCall s).mem = referenceMemory s :=
  invocation_refines_disjoint s running stackApart target

private theorem prefix_pc {permissions : Permissions} {base : Val} {s t : Cpu}
    (entry : Entry permissions base s) (k : Nat) (bound : k < 14)
    (prior : LiveRetires base k s t) : t.rip = base + BitVec.ofNat 64 offsets[k]! := by
  have expected := live_prefix entry.running entry.pc entry.loaded entry.codeApart k (by omega)
  rw [live_retires_deterministic prior expected]
  have inside : k < offsets.length := bound
  simpa [List.getElem?_eq_getElem inside, getElem!_pos offsets k inside] using
    (all_ready entry.running entry.pc k bound).2

private theorem termination : TerminationClaim := by
  intro permissions base s entry
  have standard := witness entry
  have finished := (result s entry.running entry.stackApart entry.returnTarget).2.2.1
  refine ⟨_, standard, finished, fun _ other => live_retires_deterministic other standard.1, ?_⟩
  intro k bound middle prior equalPC
  have offsetsBound : k < offsets.length := bound
  have present : offsets[k]! ∈ offsets := by
    rw [getElem!_pos offsets k offsetsBound]
    exact List.getElem_mem offsetsBound
  have small : ∀ n ∈ offsets, n < 2^64 := by decide +kernel
  apply entry.returnOutside
  rw [← finished, ← equalPC, prefix_pc entry k bound prior, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small _ present)]
  exact present

private theorem apply_writes_mem (s t : Cpu) (equal : s.mem = t.mem) (writes : List (Val × BitVec 8)) :
    (applyStateWrites s writes).mem = (applyStateWrites t writes).mem := by
  induction writes generalizing s t with
  | nil => exact equal
  | cons w tail ih =>
    exact ih _ _ (congrArg (fun mem : Mem => mem.write w.1 w.2) equal)

private theorem step_ambient (s : Cpu) (k : Nat) (bound : k < 14) (running : s.ms = none) :
    ambient (step (instructions[k]?.getD ⟨.ret, 1⟩) s) = ambient s := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ambient, instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.writeMem, Cpu.undefBit, Regs.get, Regs.set, Flags.rotMasked,
      Flags.rotReduced]
  all_goals split <;> simp [Cpu.halt, running]

private theorem prefix_ambient {permissions : Permissions} {base : Val} {s : Cpu}
    (entry : Entry permissions base s) (k : Nat) (bound : k ≤ 14) :
    ambient (executePrefix s k) = ambient s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have less : k < 14 := by omega
    have live := (all_ready entry.running entry.pc k less).1
    exact (step_ambient (executePrefix s k) k less live).trans (ih (by omega))

private theorem data_trace_public {s t : Cpu} (inputs : inputAddresses s = inputAddresses t)
    (out : s.regs.r8 = t.regs.r8) (sp : s.regs.rsp = t.regs.rsp) : dataTrace s = dataTrace t := by
  simp only [inputAddresses, List.cons.injEq] at inputs
  obtain ⟨di, si, dx, cx⟩ := inputs
  apply List.map_congr_left
  intro k finite
  have bound : k < 14 := List.mem_range.mp finite
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [expectedDataAccess, di, si, dx, cx, out, sp]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro permissions base s entry
    have refined := result s entry.running entry.stackApart entry.returnTarget
    exact ⟨_, witness entry, refined.1, refined.2.2.2.2⟩
  · intro permissions base s entry
    have refined := result s entry.running entry.stackApart entry.returnTarget
    exact ⟨_, witness entry, executeCall_callee_saved s entry.running (modeled_return entry),
      refined.2.1, refined.2.2.1, refined.2.2.2.1⟩
  · intro permissions base s entry
    refine ⟨_, witness entry, ?_, read_footprint s, write_footprint s⟩
    intro a outside
    have framed := indexed_memory_frame a entry.running entry.pc (modeled_return entry) outside
    simpa only [executeCall_runP entry.running entry.pc] using framed
  · exact termination
  · intro permissions base s entry slots size _ code noRead noWrite
    obtain ⟨t, run, status, sp, ret, fault, bx, bp, r12, r13, r14, r15, di, si, memory⟩ :=
      invocation_concurrent_refines entry.running entry.pc entry.loaded entry.codeApart entry.stackApart
        entry.returnTarget slots size code noRead noWrite
    rw [apply_writes_mem _ {s with mem := referenceMemory s} (by rfl)] at memory
    exact ⟨t, run, status, sp, ret, fault, ⟨bx, bp, r12, r13, r14, r15, di, si⟩, memory⟩
  · intro permission base s t es et inputs out sp _
    refine ⟨_, _, witness es, witness et, data_trace_public inputs out sp, ?_⟩
    intro k bound sm tm left right
    exact (prefix_pc es k bound left).trans (prefix_pc et k bound right).symm
  · intro permissions base s entry
    have refined := result s entry.running entry.stackApart entry.returnTarget
    have frame := prefix_ambient entry 14 (by decide)
    rw [executePrefix_complete] at frame
    exact ⟨_, witness entry, refined.1, refined.2.2.2.2, frame⟩
  · exact ⟨fixed_retirement_count, instructions_timingAllowed, termination⟩
  · intro permissions base s entry
    have frame := prefix_ambient entry 14 (by decide)
    rw [executePrefix_complete] at frame
    exact ⟨_, witness entry, frame, (result s entry.running entry.stackApart entry.returnTarget).2.2.2.1⟩

end Libp2p.YamuxHeader.X86_64
