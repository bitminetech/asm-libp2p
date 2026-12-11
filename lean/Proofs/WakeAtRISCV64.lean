import Proofs.WakeAtRISCV64Locality
import Proofs.WakeAtReference
import Requirements.WakeAtRISCV64Equal

namespace Libp2p.WakeAt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 6)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem tail {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (stable : Stable p s t) (loaded : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base 4)) (link : s.regs.get? .x1 = some stop) :
    ∃ f, ClosedExecution base stop (PeerSafe p base input output stop) t
      (([4, 5] : List (Fin 6)).map (publicEvent base input output)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = t.mem := by
  let u := writeAdvanced base 4 t .x10 0#64
  let f := jumpAdvanced base 5 u stop
  have zero : ClosedSingle p base input output stop 4 t u :=
    closed_write b stable loaded 4 pc .x10 0 (by decide)
      (fun m _ => Libp2p.VarintLength.RISCV64.execute_zero m)
  have stableU := stable_write stable base 4 .x10 0 (by decide)
  have pcU : u.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  have ret : ClosedSingle p base input output stop 5 u f :=
    closed_return b stableU loaded 5 pcU rfl ((stableU.1.registers .x1 rfl).trans link)
  refine ⟨f, ?_, stable_branch stableU base 5 stop, ?_, rfl⟩
  · exact zero.cons (ret.cons (.done _ (read_put _ _ _)))
  · simp (disch := decide) only [f, u, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put,
      read_put_other]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2500000 in
theorem refinement {p : Placement} {s : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (inputArg : s.regs.get? .x11 = some input) (outputArg : s.regs.get? .x10 = some output)
    (link : s.regs.get? .x1 = some stop) :
    ∃ f, ClosedExecution base stop (PeerSafe p base input output stop) s
      (publicTrace base input output (decide (word p s input < word p s output))) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = referenceMemory p s input output := by
  let proposed := word p s input
  let current := word p s output
  let t1 := writeAdvanced base 0 s .x12 proposed
  let t2 := writeAdvanced base 1 t1 .x13 current
  have step0 : ClosedSingle p base input output stop 0 s t1 := by
    apply closed_load b (Stable.refl p s) rfl loaded 0 pc input (Or.inl rfl)
      (.Regidx 11) (.Regidx 12) .x12 (by decide) rfl rfl
    · intro m settings
      apply readX11
      simpa only [settings, prepared, read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)] using inputArg
    · intro u v
      rfl
  have stable1 := stable_write (Stable.refl p s) base 0 .x12 proposed (by decide)
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  have output1 : t1.regs.get? .x10 = some output := by
    simpa (disch := decide) only [t1, writeAdvanced, finishAt, prepared, read_put_other] using outputArg
  have step1 : ClosedSingle p base input output stop 1 t1 t2 := by
    apply closed_load b stable1 rfl loaded 1 pc1 output (Or.inr rfl)
      (.Regidx 10) (.Regidx 13) .x13 (by decide) rfl rfl
    · intro m settings
      apply readX10
      simpa only [settings, prepared, read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)] using output1
    · intro u v
      rfl
  have stable2 := stable_write stable1 base 1 .x13 current (by decide)
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  have value12 : t2.regs.get? .x12 = some proposed := by
    simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have value13 : t2.regs.get? .x13 = some current := by
    simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have edge0 : observe base (siteAt 0) s = publicEvent base input output 0 := by
    change Observation.mk _ _ ((s.regs.get? .x11).map (fun p => (p, 8))) = _
    rw [inputArg]
    rfl
  have edge1 : observe base (siteAt 1) t1 = publicEvent base input output 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x10).map (fun p => (p, 8))) = _
    rw [output1]
    rfl
  have edge2 : observe base (siteAt 2) t2 = publicEvent base input output 2 := rfl
  have branch := closed_branch b stable2 loaded pc2 proposed current value12 value13
  by_cases earlier : proposed < current
  · let t3 := fallthrough base 2 t2
    let t4 := stored base (p.physical output) proposed t3
    have step2 : ClosedSingle p base input output stop 2 t2 t3 := by
      simpa only [decide_eq_true earlier, afterBranch, if_true] using branch
    have stable3 := stable_fallthrough stable2 base 2
    have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
      rw [← next_pc base 2 3 (by decide)]
      exact read_put _ _ _
    have output3 : t3.regs.get? .x10 = some output := by
      simpa (disch := decide) only [t3, t2, fallthrough, writeAdvanced, finishAt, prepared,
        read_put_other] using output1
    have value3 : t3.regs.get? .x12 = some proposed := by
      simp (disch := decide) only [t3, fallthrough, prepared, read_put_other, value12]
    have step3 : ClosedSingle p base input output stop 3 t3 t4 :=
      closed_store b stable3 loaded pc3 output3 proposed value3
    have edge3 : observe base (siteAt 3) t3 = publicEvent base input output 3 := by
      change Observation.mk _ _ ((t3.regs.get? .x10).map (fun p => (p, 8))) = _
      rw [output3]
      rfl
    have stable4 := (stable_patch b (stable3.put .nextPC (sequentialTarget base 3) rfl) proposed).put .PC (sequentialTarget base 3) rfl
    have loaded4 := image_patched (t := prepared base 3 t3) b loaded proposed
    have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
      rw [← next_pc base 3 4 (by decide)]
      exact read_put _ _ _
    obtain ⟨final, rest, stableF, status, mem⟩ := tail b stable4 loaded4 pc4 link
    refine ⟨final, ?_, stableF, status, ?_⟩
    · have run := step0.cons (step1.cons (step2.cons (step3.cons rest)))
      rw [edge0, edge1, edge2, edge3] at run
      have test : word p s input < word p s output := earlier
      simpa only [publicTrace, executionPath, decide_eq_true test, if_true] using run
    · rw [mem, referenceMemory, if_pos earlier, deadline_eq, if_pos earlier]
      exact patchWord_mem_congr (prepared base 3 t3) s _ _ rfl
  · let t4 := jumpAdvanced base 2 t2 (sitePC base 4)
    have step2 : ClosedSingle p base input output stop 2 t2 t4 := by
      simpa only [decide_eq_false earlier, afterBranch, Bool.false_eq_true, if_false] using branch
    have stable4 := stable_branch stable2 base 2 (sitePC base 4)
    have pc4 : t4.regs.get? .PC = some (sitePC base 4) := read_put _ _ _
    obtain ⟨final, rest, stableF, status, mem⟩ := tail b stable4 loaded pc4 link
    refine ⟨final, ?_, stableF, status, ?_⟩
    · have run := step0.cons (step1.cons (step2.cons rest))
      rw [edge0, edge1, edge2] at run
      have test : ¬ word p s input < word p s output := earlier
      simpa only [publicTrace, executionPath, decide_eq_false test, Bool.false_eq_true, if_false] using run
    · rw [mem, referenceMemory, if_neg earlier]
      rfl

end Libp2p.WakeAt.RISCV64
