import Proofs.CopyARM64TraceBounds

namespace Libp2p.Copy.ARM64

open Arm64

private theorem referenceBridge {base : Word} {s : State} {ext aux : Nat}
    (e : Entry base s ext aux) :
    ((callPlan s).1, outcomeBytes s.mem (callPlan s).2) = expected s :=
  plan_runJob (byteView s.mem) e.layout

private theorem capacityRoom (s : State) (room : Capacity (readJob s)) :
    (callPlan s).1 ≠ 1 := by
  let job := readJob s
  have dst : machineRoom job.destinationOffset job.count job.stateExtent = true := by
    rw [machineRoom_exact]
    exact (withinExtent_eq ..).mpr room.1
  have src : machineRoom job.sourceOffset job.count
      (if job.mode = 0 then job.sourceExtent else job.stateExtent) = true := by
    rw [machineRoom_exact]
    exact (withinExtent_eq ..).mpr room.2
  change (wordPlan job _ _).1 ≠ 1
  by_cases separate : job.mode = 0
  · rw [if_pos separate] at src
    simp [wordPlan, dst, separate, src]
  · rw [if_neg separate] at src
    simp only [wordPlan, dst, Bool.not_true, Bool.false_eq_true, if_false, if_neg separate]
    split <;> omega

theorem serialExecution {base : Word} {s : State} {ext aux : Nat}
    (e : Entry base s ext aux) : ∃ t, Serial base s t ∧
      StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
      ABI s t ∧ Result s t ∧ ((expected s).1 ≠ 0 → t.mem = s.mem) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧
      Shadow t.mem (outcomeBytes s.mem (callPlan s).2) := by
  have rights := fun src dst count => payloadRights (src := src) (dst := dst) (count := count) e.layout e.buffers e.sourceMatch e.stateMatch
  obtain ⟨t, run, returns, atReturn, status, kept, live, shadow, rollback, perm⟩ :=
    invoke e.image e.live e.pc e.descriptorRead e.returnOutside rights
  have bridge := referenceBridge e
  have codeEq : (callPlan s).1 = (expected s).1 := congrArg Prod.fst bridge
  have bytesEq : outcomeBytes s.mem (callPlan s).2 = (expected s).2 := congrArg Prod.snd bridge
  have result : Result s t := ⟨status.trans (congrArg (BitVec.ofNat 64) codeEq), bytesEq ▸ shadow⟩
  refine ⟨t, run, returns, ⟨atReturn, live, kept⟩, result, ?_, perm, shadow⟩
  intro failed
  apply rollback
  rcases resultKind (readJob s) (s.readReg64 .x1) (s.readReg64 .x2) with h | ⟨src, dst, count, h⟩
  · exact h.2
  · exact False.elim (failed (codeEq.symm.trans (congrArg Prod.fst h)))

theorem memoryFrame {base : Word} {s t : State} {ext aux : Nat}
    (e : Entry base s ext aux) (view : Shadow t.mem (outcomeBytes s.mem (callPlan s).2)) :
    ∀ a < 2^64, ¬Within (s.readReg64 .x2).toNat aux a → byteView t.mem a = byteView s.mem a := by
  intro a fit outside
  have known := view a fit
  cases p : (callPlan s).2 with
  | none => simpa only [p, outcomeBytes] using known
  | some triple =>
    obtain ⟨src, dst, count⟩ := triple
    obtain ⟨r, planned, _, dest, n⟩ := plan_ranges e.layout p
    obtain ⟨_, included, _⟩ := resolved_bounds _ _ _ _ e.layout planned
    have actual : (readJob s).toJob.stateExtent = aux := e.stateMatch
    rw [dest, n, actual] at included
    have frame : ¬Within dst.toNat count.toNat a := by
      intro inside
      have offset : a - dst.toNat < count.toNat := by
        unfold Within at inside
        omega
      have access := included _ offset
      have eq : dst.toNat + (a - dst.toNat) = a := by
        unfold Within at inside
        omega
      rw [eq] at access
      exact outside access
    simpa only [p, outcomeBytes, reference, if_neg frame] using known

theorem referenceClaim : ReferenceClaim := by
  intro base s ext aux e
  obtain ⟨t, run, _, _, result, rollback, _, _⟩ := serialExecution e
  refine ⟨t, run, result, rollback, ?_⟩
  intro enough
  have same : (callPlan s).1 = (expected s).1 := congrArg Prod.fst (referenceBridge e)
  exact same ▸ capacityRoom s enough

theorem abiClaim : ABIClaim := by
  intro base s ext aux e
  obtain ⟨t, run, _, frame, _, _, _, _⟩ := serialExecution e
  exact ⟨t, run, frame⟩

theorem memoryClaim : MemoryClaim := by
  intro base s ext aux e
  obtain ⟨t, run, _, _, _, _, _, shadow⟩ := serialExecution e
  exact ⟨t, run, fun _ seen _ touched => callAccess e seen touched, memoryFrame e shadow⟩

theorem terminationClaim : TerminationClaim := by
  intro base s ext aux e
  obtain ⟨t, run, returns, abi, _, _, _, _⟩ := serialExecution e
  exact ⟨t, run, returns, abi.1, callLength _ _⟩

theorem concurrencyClaim : ConcurrencyClaim := by
  intro base s ext aux e slots limit permitted outside
  have rights := fun src dst count => payloadRights (src := src) (dst := dst) (count := count) e.layout e.buffers e.sourceMatch e.stateMatch
  obtain ⟨t, sched, pc, status, kept, live, expectedView⟩ :=
    invokeScheduled e.image e.live e.pc e.descriptorRead e.returnOutside rights slots limit permitted outside
  have same : (callPlan s).1 = (expected s).1 := congrArg Prod.fst (referenceBridge e)
  exact ⟨t, sched, ⟨pc, live, kept⟩, status.trans (congrArg (BitVec.ofNat 64) same), expectedView⟩

theorem publicTraceClaim : PublicTraceClaim := by
  intro base s t ns nt ms mt e f job jobPointer src dst
  obtain ⟨a, runA, _⟩ := serialExecution e
  obtain ⟨b, runB, _⟩ := serialExecution f
  exact ⟨a, b, runA, runB, by simp only [callTrace, callPlan, jobPointer, job, src, dst]⟩

theorem disclosureClaim : DisclosureClaim := by
  intro base s ext aux e
  obtain ⟨t, run, _, abi, result, _, _, _⟩ := serialExecution e
  exact ⟨t, run, result, abi.2.2.1⟩

theorem timingClaim : TimingClaim := ⟨by decide +kernel, terminationClaim⟩

theorem effectsClaim : EffectsClaim := by
  intro base s ext aux e
  obtain ⟨t, run, _, frame, _, _, perm, _⟩ := serialExecution e
  exact ⟨t, run, frame.2.2.1, perm⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨referenceClaim, abiClaim, memoryClaim, terminationClaim, concurrencyClaim,
    publicTraceClaim, disclosureClaim, timingClaim, effectsClaim⟩

end Libp2p.Copy.ARM64
