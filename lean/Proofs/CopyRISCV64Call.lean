import Proofs.CopyRISCV64Execute

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def callTracePlan (job : WordJob) (plan : Nat × Option (Word × Word × Word)) : List Index :=
  validationTrace job ++ match plan.2 with
  | some (source, destination, count) => fullPayloadTrace source destination count ++ [41, 42]
  | none => if plan.1 = 1 then [43, 44] else [45, 46]

def callTrace (job : WordJob) (src dst : Word) : List Index :=
  callTracePlan job (wordPlan job src dst)

def callAccessPlan (job : WordJob) (arg : Address) (plan : Nat × Option (Word × Word × Word)) :
    List DataAccess :=
  validationAccess job arg ++ match plan.2 with
  | some (source, destination, count) => fullPayloadAccess source destination count
  | none => []

def callAccess (job : WordJob) (arg : Address) (src dst : Word) : List DataAccess :=
  callAccessPlan job arg (wordPlan job src dst)

theorem Exit.accessFree {i j : Index} {status : Word} (exit : Exit i j status) :
    ∀ k ∈ [i, j], AccessFree k := by
  intro k hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl <;> cases exit <;> trivial

def callMachinePlan (p : Placement) (plan : Nat × Option (Word × Word × Word)) (s : Machine) : Machine :=
  match plan.2 with
  | some (source, destination, count) => payloadMachine p source destination count s
  | none => s

def callMachine (p : Placement) (job : WordJob) (src dst : Word) (s : Machine) : Machine :=
  callMachinePlan p (wordPlan job src dst) s

theorem payloadMachine_mem {p : Placement} (src dst count : Word) {s t : Machine}
    (same : s.mem = t.mem) : (payloadMachine p src dst count s).mem = (payloadMachine p src dst count t).mem :=
  copyBytes_mem _ _ _ (copyWords_mem _ _ _ same)

theorem planShape (job : WordJob) (src dst : Word) :
    (wordPlan job src dst).2 = none →
      (wordPlan job src dst).1 = 1 ∨ (wordPlan job src dst).1 = 2 := by
  cases dh : machineRoom job.destinationOffset job.count job.stateExtent <;>
    cases sh : machineRoom job.sourceOffset job.count job.sourceExtent <;>
    cases wh : machineRoom job.sourceOffset job.count job.stateExtent <;>
    cases safe : machineForwardSafe job.sourceOffset job.destinationOffset job.count <;>
    by_cases z : job.mode = 0 <;> by_cases one : job.mode = 1 <;>
    by_cases empty : job.sourceExtent = 0 <;>
    simp [wordPlan, dh, sh, wh, safe, z, one, empty]
  all_goals split <;> simp_all

theorem planSuccess (job : WordJob) (src dst source destination count : Word) :
    (wordPlan job src dst).2 = some (source, destination, count) → (wordPlan job src dst).1 = 0 := by
  cases dh : machineRoom job.destinationOffset job.count job.stateExtent <;>
    cases sh : machineRoom job.sourceOffset job.count job.sourceExtent <;>
    cases wh : machineRoom job.sourceOffset job.count job.stateExtent <;>
    cases safe : machineForwardSafe job.sourceOffset job.destinationOffset job.count <;>
    by_cases z : job.mode = 0 <;> by_cases one : job.mode = 1 <;>
    by_cases empty : job.sourceExtent = 0 <;>
    simp [wordPlan, dh, sh, wh, safe, z, one, empty]
  all_goals split <;> simp_all

theorem invoke {p : Placement} {base arg src dst target : Address} {s : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (reads : DescriptorReads inputs arg)
    (argument : GPR.descriptor.get s = some arg)
    (source : GPR.source.get s = some src) (destination : GPR.dest.get s = some dst)
    (link : s.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1)
    (outside : ∀ i : Index, sitePC base i ≠ target)
    (permissions : ∀ source destination count,
      (wordPlan (readCopyJob p s arg) src dst).2 = some (source, destination, count) →
        (∃ r ∈ inputs, Span r source count.toNat) ∧ Span output destination count.toNat) :
    ∃ t, FirstReturn base target (callTrace (readCopyJob p s arg) src dst) s t ∧
      LocalAccess p base inputs output (callTrace (readCopyJob p s arg) src dst) (callAccess (readCopyJob p s arg) arg src dst) s t ∧
      Frame p output s t ∧ t.mem = (callMachine p (readCopyJob p s arg) src dst s).mem ∧
      GPR.descriptor.get t = some (BitVec.ofNat 64 (wordPlan (readCopyJob p s arg) src dst).1) := by
  let job := readCopyJob p s arg
  let plan := wordPlan job src dst
  change ∃ t, FirstReturn base target (callTracePlan job plan) s t ∧
    LocalAccess p base inputs output (callTracePlan job plan) (callAccessPlan job arg plan) s t ∧ Frame p output s t ∧
    t.mem = (callMachinePlan p plan s).mem ∧ GPR.descriptor.get t = some (BitVec.ofNat 64 plan.1)
  obtain ⟨a, validated, fa, ma, ready⟩ := validate boundary code pc reads argument source destination
  have linkA : a.regs.get? .x1 = some target := (fa.stable.1.registers .x1 rfl).trans link
  change planReady base plan a at ready
  cases path : plan.2
  · obtain low | invalid := planShape job src dst path
    · change plan.1 = 1 at low
      simp only [planReady, path, low, if_true] at ready
      obtain ⟨t, finish, frame, returned, status, same⟩ :=
        fa.finish boundary code Exit.tooSmall ready linkA even
      have log := validated.append (finish.accessFree Exit.tooSmall.accessFree)
      have observed : LocalAccess p base inputs output (callTracePlan job plan) (callAccessPlan job arg plan) s t := by
        simpa only [callTracePlan, callAccessPlan, path, low, if_true, List.append_nil] using log
      refine ⟨t, observed.path.run.firstReturn returned outside, observed, frame,
        ?_, ?_⟩
      · simpa only [callMachinePlan, path] using same.trans ma
      · simpa only [low] using status
    · change plan.1 = 2 at invalid
      have bad : plan.1 ≠ 1 := by rw [invalid]; decide
      simp only [planReady, path, if_neg bad] at ready
      obtain ⟨t, finish, frame, returned, status, same⟩ :=
        fa.finish boundary code Exit.invalid ready linkA even
      have log := validated.append (finish.accessFree Exit.invalid.accessFree)
      have observed : LocalAccess p base inputs output (callTracePlan job plan) (callAccessPlan job arg plan) s t := by
        simpa only [callTracePlan, callAccessPlan, path, if_neg bad, List.append_nil] using log
      refine ⟨t, observed.path.run.firstReturn returned outside, observed, frame,
        ?_, ?_⟩
      · simpa only [callMachinePlan, path] using same.trans ma
      · simpa only [invalid] using status
  · rename_i tuple
    obtain ⟨inAddr, outAddr, count⟩ := tuple
    simp only [planReady, path] at ready
    obtain ⟨readable, writable⟩ := permissions _ _ _ path
    obtain ⟨b, copied, fb, pcb, mb⟩ := fa.payload boundary code ready.1 ready.2.1 ready.2.2.1
      ready.2.2.2 readable writable
    have linkB : b.regs.get? .x1 = some target := (fb.stable.1.registers .x1 rfl).trans link
    obtain ⟨t, finish, frame, returned, status, same⟩ :=
      fb.finish boundary code Exit.success pcb linkB even
    have success : plan.1 = 0 := planSuccess job src dst inAddr outAddr count path
    have log := (validated.append copied).append (finish.accessFree Exit.success.accessFree)
    have observed : LocalAccess p base inputs output (callTracePlan job plan) (callAccessPlan job arg plan) s t := by
      simpa only [callTracePlan, callAccessPlan, path, List.append_nil, List.append_assoc] using log
    refine ⟨t, observed.path.run.firstReturn returned outside, observed, frame, ?_, ?_⟩
    · simpa only [callMachinePlan, path]
        using same.trans (mb.trans (payloadMachine_mem inAddr outAddr count ma))
    · simpa only [success] using status

end Libp2p.Copy.RISCV64
