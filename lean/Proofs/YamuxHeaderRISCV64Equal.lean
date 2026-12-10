import Requirements.YamuxHeaderRISCV64Equal
import Proofs.YamuxHeaderRISCV64Timing

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem input_loan {p : Placement} {s : Machine} {base target : Address} {args : Arguments}
    (entry : Entry p s base target args) (a : Address) (member : a ∈ args.inputAddresses) :
    ∃ r ∈ args.inputs, Span r a 8 := by
  have region : (⟨a, 8⟩ : Region) ∈ args.inputs := List.mem_map_of_mem member
  exact ⟨_, region, fun i hi => region_contains_offset _ (entry.inputValid _ region) i hi⟩

private theorem witness {p : Placement} {s : Machine} {base target : Address} {args : Arguments}
    (entry : Entry p s base target args) : ∃ u, Run base target s u args ∧ Frame p args.output s u ∧
      u.regs.get? .x10 = some 0#64 ∧ OutputBytes p s u args := by
  obtain ⟨u, run, frame, returned, status, bytes⟩ := invocation_refines entry.boundary
    entry.codeValid entry.loaded entry.codeAligned entry.pc args.kind args.flags args.streamId args.length
    entry.kindReg entry.flagsReg entry.idReg entry.lengthReg entry.outputReg entry.linkReg
    entry.returnAligned entry.kindAligned entry.flagsAligned entry.idAligned entry.lengthAligned
    (input_loan entry args.kind (by simp [Arguments.inputAddresses]))
    (input_loan entry args.flags (by simp [Arguments.inputAddresses]))
    (input_loan entry args.streamId (by simp [Arguments.inputAddresses]))
    (input_loan entry args.length (by simp [Arguments.inputAddresses]))
    (fun i hi => region_contains_offset args.output entry.outputValid i hi)
  exact ⟨u, ⟨run, entry.returnOutside, returned⟩, frame, status, bytes⟩

private theorem Replay.deterministic {base : Address} {s t u : Machine} {events : List Site}
    (first : Replay base s events t) (second : Replay base s events u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next _ _ _ _ _ retired _ ih =>
    cases second with
    | next _ _ _ _ _ other tail =>
      rw [retired] at other
      cases other
      exact ih tail

private theorem access_reads (args : Arguments) (site : Site) (listed : site ∈ sites)
    {base address : Address} {width : Nat} (observed :
      (Observation.ofSite base args site).data = some (.read address width)) :
    address ∈ args.inputAddresses ∧ width = 8 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Observation.ofSite, Arguments.inputAddresses] at observed ⊢ <;>
    grind

private theorem access_writes (args : Arguments) (site : Site) (listed : site ∈ sites)
    {base address : Address} {width : Nat} (observed :
      (Observation.ofSite base args site).data = some (.write address width)) :
    ∃ off : Fin 12, address = args.header + BitVec.ofNat 64 off.val ∧ width = 1 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Observation.ofSite, Arguments.inputAddresses] at observed
  all_goals obtain ⟨rfl, rfl⟩ := observed
  · exact ⟨0, by simp, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩
  · exact ⟨3, rfl, rfl⟩
  · exact ⟨4, rfl, rfl⟩
  · exact ⟨5, rfl, rfl⟩
  · exact ⟨6, rfl, rfl⟩
  · exact ⟨7, rfl, rfl⟩
  · exact ⟨8, rfl, rfl⟩
  · exact ⟨9, rfl, rfl⟩
  · exact ⟨10, rfl, rfl⟩
  · exact ⟨11, rfl, rfl⟩

private theorem termination : TerminationClaim := by
  intro p s base target args entry
  obtain ⟨u, run, _, _, _⟩ := witness entry
  exact ⟨u, run, fixed_retirement_count, fun _ other => other.deterministic run.1.toReplay⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base target args entry
    obtain ⟨u, run, _, status, bytes⟩ := witness entry
    exact ⟨u, run, by simp [referenceBytes, fromWords, length_eq], status, bytes⟩
  · intro p s base target args entry
    obtain ⟨u, run, frame, status, _⟩ := witness entry
    exact ⟨u, run, status, frame.stable.1⟩
  · intro p s base target args entry
    obtain ⟨u, run, frame, _, _⟩ := witness entry
    refine ⟨u, run, frame, ?_, ?_⟩
    · intro event member address width observed
      obtain ⟨site, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨input, rfl⟩ := access_reads args site listed observed
      exact input_loan entry address input
    · intro event member address width observed
      obtain ⟨site, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨off, rfl, rfl⟩ := access_writes args site listed observed
      intro i hi
      have eq : i = 0 := by omega
      subst i
      simpa [Arguments.output] using region_contains_offset args.output entry.outputValid off.val off.isLt
  · exact termination
  · intro p s base target args entry slots size allowed
    obtain ⟨u, run, pc, status, regs, tags, effects, cycles, choices, _, bytes⟩ :=
      invocation_concurrent_refines entry.boundary entry.codeValid entry.loaded entry.codeAligned
        entry.pc args.kind args.flags args.streamId args.length entry.kindReg entry.flagsReg entry.idReg
        entry.lengthReg entry.outputReg entry.linkReg entry.returnAligned entry.kindAligned
        entry.flagsAligned entry.idAligned entry.lengthAligned
        (input_loan entry args.kind (by simp [Arguments.inputAddresses]))
        (input_loan entry args.flags (by simp [Arguments.inputAddresses]))
        (input_loan entry args.streamId (by simp [Arguments.inputAddresses]))
        (input_loan entry args.length (by simp [Arguments.inputAddresses]))
        (fun i hi => region_contains_offset args.output entry.outputValid i hi) slots size allowed
    exact ⟨_, interleaving_first_return run entry.returnOutside pc, status,
      ⟨regs, tags, effects, cycles, choices⟩, bytes⟩
  · intro p q s t base target args left right
    obtain ⟨u, leftRun, _, _, _⟩ := witness left
    obtain ⟨v, rightRun, _, _, _⟩ := witness right
    exact ⟨u, v, leftRun, rightRun, _, leftRun.1, rightRun.1⟩
  · exact fun _ _ _ _ _ entry => witness entry
  · exact ⟨by decide +kernel, instructions_timingAllowed, termination⟩
  · intro p s base target args entry
    obtain ⟨u, run, frame, _, _⟩ := witness entry
    exact ⟨u, run, frame.stable.1.tags, frame.stable.1.effects,
      frame.stable.1.cycles, frame.stable.1.choices⟩

end Libp2p.YamuxHeader.RISCV64
