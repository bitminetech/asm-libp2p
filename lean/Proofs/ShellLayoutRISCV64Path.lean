import Requirements.ShellLayoutRISCV64Equal
import Proofs.ShellLayoutRISCV64Locality
import Proofs.ShellLayoutReference

namespace Libp2p.ShellLayout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem patch_regs (s : Machine) (a v : Address) :
    (patchWord s a v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    exact ih _

private theorem next_pc (base : Address) (i j : Fin 29)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem fail_tail {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (link : s.regs.get? .x1 = some stop) (atPC : t.regs.get? .PC = some (sitePC base 27)) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output) t [publicEvent base input output 27, publicEvent base input output 28] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 2#64 ∧ final.mem = s.mem := by
  let u := writeAdvanced base 27 t .x10 2#64
  let final := jumpAdvanced base 28 u stop
  have step27 : ClosedSingle p base input output stop 27 t u := by
    exact closed_write b stable (MemStable.image same imageHere) 27 atPC .x10 2#64 (by decide)
      (fun m _ => scalar_27 m)
  have stableU : Stable p s u := stable_write stable _ _ _ _ rfl
  have pcU : u.regs.get? .PC = some (sitePC base 28) := by
    rw [← next_pc base 27 28 (by decide)]
    exact read_put _ _ _
  have step28 : ClosedSingle p base input output stop 28 u final := by
    exact closed_return b stableU (MemStable.image same imageHere) 28 pcU rfl
      ((stableU.1.registers .x1 rfl).trans link)
  have replay := step27.cons (step28.cons (ClosedExecution.done final (read_put _ _ _)))
  refine ⟨final, replay, stable_branch stableU _ _ _, ?_, same⟩
  simp (disch := decide) only [final, u, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem invoke {p : Placement} {s : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (arg : s.regs.get? .x10 = some input)
    (out : s.regs.get? .x11 = some output)
    (link : s.regs.get? .x1 = some stop) :
    let params := callParams p s input
    ∃ final, ClosedExecution base stop (PeerSafe p base input output) s (publicTrace base input output params) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some (reference params).status ∧
      final.mem = match reference params with
        | .invalidConfig => s.mem
        | .ok size => (writeLayout p s output params size).mem := by
  let params := callParams p s input
  change ∃ final, ClosedExecution base stop (PeerSafe p base input output) s (publicTrace base input output params) final ∧
    Stable p s final ∧ final.regs.get? .x10 = some (reference params).status ∧
    final.mem = match reference params with
      | .invalidConfig => s.mem
      | .ok size => (writeLayout p s output params size).mem
  let cap := params.capacity
  let buf := params.buffer
  let rounded := (buf + 7#64) &&& 0xfffffffffffffff8#64
  let stride := rounded + 32#64
  let fixed := (cap + 24#64) * 16#64 + 264#64
  let size := cap * stride + fixed
  let t0 := s
  have stable0 : Stable p s t0 := Stable.refl _ _
  have pc0 : t0.regs.get? .PC = some (sitePC base 0) := entry
  have evenFailure : Sail.BitVec.access (base + 76#64) 0 = 0#1 :=
    Libp2p.VarintLength.RISCV64.aligned_offset base b.even 76 (by decide)
  let t1 := writeAdvanced base 0 t0 .x12 cap
  have step0 : ClosedSingle p base input output stop 0 t0 t1 :=
    closed_load_0 b stable0 rfl imageHere arg pc0
  have stable1 : Stable p s t1 := stable_write stable0 _ _ _ _ rfl
  have event0 : observe base (siteAt 0) t0 = publicEvent base input output 0 := by
    change Observation.mk (sitePC base 0) (granulesAt (sitePC base 0) (siteAt 0).encoding)
      ((t0.regs.get? .x10).map (· + 0#64)) =
      Observation.mk (sitePC base 0) (granulesAt (sitePC base 0) (siteAt 0).encoding) (some input)
    rw [show t0.regs.get? .x10 = some input from arg, Option.map_some, BitVec.add_zero]
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x13 buf
  have step1 : ClosedSingle p base input output stop 1 t1 t2 :=
    closed_load_1 b stable1 rfl imageHere (show t1.regs.get? .x10 = some input by
    simp (disch := decide) only [t0, t1, writeAdvanced, finishAt, prepared, read_put_other]
    exact arg) pc1
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have event1 : observe base (siteAt 1) t1 = publicEvent base input output 1 := by
    have atArg := (show t1.regs.get? .x10 = some input by
    simp (disch := decide) only [t0, t1, writeAdvanced, finishAt, prepared, read_put_other]
    exact arg)
    simp only [observe, publicEvent, sitePC, siteAt, sites, atArg, Option.map_some, if_true]
    rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  have choice2 : ClosedSingle p base input output stop 2 t2
      (if cap = 0#64 then jumpAdvanced base 2 t2 (base + 76#64) else fallthrough base 2 t2) := by
    exact closed_branch b stable2 (MemStable.image rfl imageHere) 2
      pc2 (base + 76#64) (cap = 0#64)
      (fun m sameRegs compressed => scalar_2 m base cap (show m.regs.get? .PC = _ by
          rw [sameRegs]
          exact (read_put_other t2 .nextPC .PC (sequentialTarget base 2) (by decide)).trans pc2)
        (show m.regs.get? .x12 = some cap by
      rw [sameRegs]
      simp (disch := decide) only [t1, t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]) evenFailure compressed)
  have event2 : observe base (siteAt 2) t2 = publicEvent base input output 2 := rfl
  by_cases take2 : cap = 0#64
  · let failed := jumpAdvanced base 2 t2 (base + 76#64)
    have taken : ClosedSingle p base input output stop 2 t2 failed := by
      simpa only [take2, if_true] using choice2
    obtain ⟨final, tail, finalStable, status, memory⟩ :=
      fail_tail b (stable_branch stable2 _ _ _) rfl imageHere link (read_put _ _ _)
    have invalid : ¬ valid params := by
      unfold valid
      change ¬ (1 ≤ cap.toNat ∧ cap.toNat ≤ 65536 ∧ 4096 ≤ buf.toNat ∧ buf.toNat ≤ 1073741824)
      rw [take2]
      simp
    have replay := step0.cons (step1.cons (taken.cons tail))
    refine ⟨final, ?_, finalStable, ?_, ?_⟩
    · have path : executionPath params = [0, 1, 2, 27, 28] := by
        unfold executionPath
        rw [if_pos take2]
      rw [publicTrace, path]
      rw [event0, event1, event2] at replay
      exact replay
    · simpa only [reference, invalid, if_false, ShellSize.Result.status] using status
    · simpa only [reference, invalid, if_false] using memory
  let t3 := fallthrough base 2 t2
  have step2 : ClosedSingle p base input output stop 2 t2 t3 := by
    simpa only [take2, if_false] using choice2
  have stable3 : Stable p s t3 := stable_fallthrough stable2 _ _
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced base 3 t3 .x5 (65536#64)
  have step3 : ClosedSingle p base input output stop 3 t3 t4 :=
    closed_write b stable3 (MemStable.image rfl imageHere) 3 pc3 .x5 _ (by decide)
      (fun m _ => scalar_3 m)
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have event3 : observe base (siteAt 3) t3 = publicEvent base input output 3 := rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  have choice4 : ClosedSingle p base input output stop 4 t4
      (if 65536 < cap.toNat then jumpAdvanced base 4 t4 (base + 76#64) else fallthrough base 4 t4) := by
    exact closed_branch b stable4 (MemStable.image rfl imageHere) 4
      pc4 (base + 76#64) (65536 < cap.toNat)
      (fun m sameRegs compressed => scalar_4 m base 65536#64 cap (show m.regs.get? .PC = _ by
          rw [sameRegs]
          exact (read_put_other t4 .nextPC .PC (sequentialTarget base 4) (by decide)).trans pc4)
        (show m.regs.get? .x5 = some 65536#64 by
      rw [sameRegs]
      simp (disch := decide) only [t4, writeAdvanced, finishAt, prepared, read_put, read_put_other]) (show m.regs.get? .x12 = some cap by
      rw [sameRegs]
      simp (disch := decide) only [t1, t2, t3, t4, writeAdvanced, finishAt, fallthrough, prepared, read_put, read_put_other]) evenFailure compressed)
  have event4 : observe base (siteAt 4) t4 = publicEvent base input output 4 := rfl
  by_cases take4 : 65536 < cap.toNat
  · let failed := jumpAdvanced base 4 t4 (base + 76#64)
    have taken : ClosedSingle p base input output stop 4 t4 failed := by
      simpa only [take4, if_true] using choice4
    obtain ⟨final, tail, finalStable, status, memory⟩ :=
      fail_tail b (stable_branch stable4 _ _ _) rfl imageHere link (read_put _ _ _)
    have invalid : ¬ valid params := by
      unfold valid
      change ¬ (1 ≤ cap.toNat ∧ cap.toNat ≤ 65536 ∧ 4096 ≤ buf.toNat ∧ buf.toNat ≤ 1073741824)
      omega
    have replay := step0.cons (step1.cons (step2.cons (step3.cons (taken.cons tail))))
    refine ⟨final, ?_, finalStable, ?_, ?_⟩
    · have path : executionPath params = [0, 1, 2, 3, 4, 27, 28] := by
        unfold executionPath
        rw [if_neg take2, if_pos take4]
      rw [publicTrace, path]
      rw [event0, event1, event2, event3, event4] at replay
      exact replay
    · simpa only [reference, invalid, if_false, ShellSize.Result.status] using status
    · simpa only [reference, invalid, if_false] using memory
  let t5 := fallthrough base 4 t4
  have step4 : ClosedSingle p base input output stop 4 t4 t5 := by
    simpa only [take4, if_false] using choice4
  have stable5 : Stable p s t5 := stable_fallthrough stable4 _ _
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x5 (4096#64)
  have step5 : ClosedSingle p base input output stop 5 t5 t6 :=
    closed_write b stable5 (MemStable.image rfl imageHere) 5 pc5 .x5 _ (by decide)
      (fun m _ => scalar_5 m)
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have event5 : observe base (siteAt 5) t5 = publicEvent base input output 5 := rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  have choice6 : ClosedSingle p base input output stop 6 t6
      (if buf.toNat < 4096 then jumpAdvanced base 6 t6 (base + 76#64) else fallthrough base 6 t6) := by
    exact closed_branch b stable6 (MemStable.image rfl imageHere) 6
      pc6 (base + 76#64) (buf.toNat < 4096)
      (fun m sameRegs compressed => scalar_6 m base buf 4096#64 (show m.regs.get? .PC = _ by
          rw [sameRegs]
          exact (read_put_other t6 .nextPC .PC (sequentialTarget base 6) (by decide)).trans pc6)
        (show m.regs.get? .x13 = some buf by
      rw [sameRegs]
      simp (disch := decide) only [t2, t3, t4, t5, t6, writeAdvanced, finishAt, fallthrough, prepared, read_put, read_put_other]) (show m.regs.get? .x5 = some 4096#64 by
      rw [sameRegs]
      simp (disch := decide) only [t6, writeAdvanced, finishAt, prepared, read_put, read_put_other]) evenFailure compressed)
  have event6 : observe base (siteAt 6) t6 = publicEvent base input output 6 := rfl
  by_cases take6 : buf.toNat < 4096
  · let failed := jumpAdvanced base 6 t6 (base + 76#64)
    have taken : ClosedSingle p base input output stop 6 t6 failed := by
      simpa only [take6, if_true] using choice6
    obtain ⟨final, tail, finalStable, status, memory⟩ :=
      fail_tail b (stable_branch stable6 _ _ _) rfl imageHere link (read_put _ _ _)
    have invalid : ¬ valid params := by
      unfold valid
      change ¬ (1 ≤ cap.toNat ∧ cap.toNat ≤ 65536 ∧ 4096 ≤ buf.toNat ∧ buf.toNat ≤ 1073741824)
      omega
    have replay := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (taken.cons tail))))))
    refine ⟨final, ?_, finalStable, ?_, ?_⟩
    · have path : executionPath params = [0, 1, 2, 3, 4, 5, 6, 27, 28] := by
        unfold executionPath
        rw [if_neg take2, if_neg take4, if_pos take6]
      rw [publicTrace, path]
      rw [event0, event1, event2, event3, event4, event5, event6] at replay
      exact replay
    · simpa only [reference, invalid, if_false, ShellSize.Result.status] using status
    · simpa only [reference, invalid, if_false] using memory
  let t7 := fallthrough base 6 t6
  have step6 : ClosedSingle p base input output stop 6 t6 t7 := by
    simpa only [take6, if_false] using choice6
  have stable7 : Stable p s t7 := stable_fallthrough stable6 _ _
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced base 7 t7 .x5 (1073741824#64)
  have step7 : ClosedSingle p base input output stop 7 t7 t8 :=
    closed_write b stable7 (MemStable.image rfl imageHere) 7 pc7 .x5 _ (by decide)
      (fun m _ => scalar_7 m)
  have stable8 : Stable p s t8 := stable_write stable7 _ _ _ _ rfl
  have event7 : observe base (siteAt 7) t7 = publicEvent base input output 7 := rfl
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  have choice8 : ClosedSingle p base input output stop 8 t8
      (if 1073741824 < buf.toNat then jumpAdvanced base 8 t8 (base + 76#64) else fallthrough base 8 t8) := by
    exact closed_branch b stable8 (MemStable.image rfl imageHere) 8
      pc8 (base + 76#64) (1073741824 < buf.toNat)
      (fun m sameRegs compressed => scalar_8 m base 1073741824#64 buf (show m.regs.get? .PC = _ by
          rw [sameRegs]
          exact (read_put_other t8 .nextPC .PC (sequentialTarget base 8) (by decide)).trans pc8)
        (show m.regs.get? .x5 = some 1073741824#64 by
      rw [sameRegs]
      simp (disch := decide) only [t8, writeAdvanced, finishAt, prepared, read_put, read_put_other]) (show m.regs.get? .x13 = some buf by
      rw [sameRegs]
      simp (disch := decide) only [t2, t3, t4, t5, t6, t7, t8, writeAdvanced, finishAt, fallthrough, prepared, read_put, read_put_other]) evenFailure compressed)
  have event8 : observe base (siteAt 8) t8 = publicEvent base input output 8 := rfl
  by_cases take8 : 1073741824 < buf.toNat
  · let failed := jumpAdvanced base 8 t8 (base + 76#64)
    have taken : ClosedSingle p base input output stop 8 t8 failed := by
      simpa only [take8, if_true] using choice8
    obtain ⟨final, tail, finalStable, status, memory⟩ :=
      fail_tail b (stable_branch stable8 _ _ _) rfl imageHere link (read_put _ _ _)
    have invalid : ¬ valid params := by
      unfold valid
      change ¬ (1 ≤ cap.toNat ∧ cap.toNat ≤ 65536 ∧ 4096 ≤ buf.toNat ∧ buf.toNat ≤ 1073741824)
      omega
    have replay := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (taken.cons tail))))))))
    refine ⟨final, ?_, finalStable, ?_, ?_⟩
    · have path : executionPath params = [0, 1, 2, 3, 4, 5, 6, 7, 8, 27, 28] := by
        unfold executionPath
        rw [if_neg take2, if_neg take4, if_neg take6, if_pos take8]
      rw [publicTrace, path]
      rw [event0, event1, event2, event3, event4, event5, event6, event7, event8] at replay
      exact replay
    · simpa only [reference, invalid, if_false, ShellSize.Result.status] using status
    · simpa only [reference, invalid, if_false] using memory
  let t9 := fallthrough base 8 t8
  have step8 : ClosedSingle p base input output stop 8 t8 t9 := by
    simpa only [take8, if_false] using choice8
  have stable9 : Stable p s t9 := stable_fallthrough stable8 _ _
  have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
    rw [← next_pc base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced base 9 t9 .x13 (buf + 7#64)
  have step9 : ClosedSingle p base input output stop 9 t9 t10 :=
    closed_write b stable9 (MemStable.image rfl imageHere) 9 pc9 .x13 _ (by decide)
      (fun m sameRegs => scalar_9 m buf (show m.regs.get? .x13 = some buf by
    rw [sameRegs]
    simp (disch := decide) only [t2, t3, t4, t5, t6, t7, t8, t9, writeAdvanced, finishAt, fallthrough, prepared, read_put, read_put_other]))
  have stable10 : Stable p s t10 := stable_write stable9 _ _ _ _ rfl
  have event9 : observe base (siteAt 9) t9 = publicEvent base input output 9 := rfl
  have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
    rw [← next_pc base 9 10 (by decide)]
    exact read_put _ _ _
  let t11 := writeAdvanced base 10 t10 .x13 rounded
  have step10 : ClosedSingle p base input output stop 10 t10 t11 :=
    closed_write b stable10 (MemStable.image rfl imageHere) 10 pc10 .x13 _ (by decide)
      (fun m sameRegs => scalar_10 m (buf + 7#64) (show m.regs.get? .x13 = some (buf + 7#64) by
    rw [sameRegs]
    simp (disch := decide) only [t10, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable11 : Stable p s t11 := stable_write stable10 _ _ _ _ rfl
  have event10 : observe base (siteAt 10) t10 = publicEvent base input output 10 := rfl
  have pc11 : t11.regs.get? .PC = some (sitePC base 11) := by
    rw [← next_pc base 10 11 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced base 11 t11 .x14 stride
  have step11 : ClosedSingle p base input output stop 11 t11 t12 :=
    closed_write b stable11 (MemStable.image rfl imageHere) 11 pc11 .x14 _ (by decide)
      (fun m sameRegs => scalar_11 m rounded (show m.regs.get? .x13 = some rounded by
    rw [sameRegs]
    simp (disch := decide) only [t11, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable12 : Stable p s t12 := stable_write stable11 _ _ _ _ rfl
  have event11 : observe base (siteAt 11) t11 = publicEvent base input output 11 := rfl
  have pc12 : t12.regs.get? .PC = some (sitePC base 12) := by
    rw [← next_pc base 11 12 (by decide)]
    exact read_put _ _ _
  let t13 := writeAdvanced base 12 t12 .x15 (264#64)
  have step12 : ClosedSingle p base input output stop 12 t12 t13 :=
    closed_write b stable12 (MemStable.image rfl imageHere) 12 pc12 .x15 _ (by decide)
      (fun m _ => scalar_12 m)
  have stable13 : Stable p s t13 := stable_write stable12 _ _ _ _ rfl
  have event12 : observe base (siteAt 12) t12 = publicEvent base input output 12 := rfl
  have pc13 : t13.regs.get? .PC = some (sitePC base 13) := by
    rw [← next_pc base 12 13 (by decide)]
    exact read_put _ _ _
  let t14 := writeAdvanced base 13 t13 .x16 (cap + 24#64)
  have step13 : ClosedSingle p base input output stop 13 t13 t14 :=
    closed_write b stable13 (MemStable.image rfl imageHere) 13 pc13 .x16 _ (by decide)
      (fun m sameRegs => scalar_13 m cap (show m.regs.get? .x12 = some cap by
    rw [sameRegs]
    simp (disch := decide) only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, writeAdvanced, finishAt, fallthrough, prepared, read_put, read_put_other]))
  have stable14 : Stable p s t14 := stable_write stable13 _ _ _ _ rfl
  have event13 : observe base (siteAt 13) t13 = publicEvent base input output 13 := rfl
  have pc14 : t14.regs.get? .PC = some (sitePC base 14) := by
    rw [← next_pc base 13 14 (by decide)]
    exact read_put _ _ _
  let t15 := writeAdvanced base 14 t14 .x5 (16#64)
  have step14 : ClosedSingle p base input output stop 14 t14 t15 :=
    closed_write b stable14 (MemStable.image rfl imageHere) 14 pc14 .x5 _ (by decide)
      (fun m _ => scalar_14 m)
  have stable15 : Stable p s t15 := stable_write stable14 _ _ _ _ rfl
  have event14 : observe base (siteAt 14) t14 = publicEvent base input output 14 := rfl
  have pc15 : t15.regs.get? .PC = some (sitePC base 15) := by
    rw [← next_pc base 14 15 (by decide)]
    exact read_put _ _ _
  let t16 := writeAdvanced base 15 t15 .x16 ((cap + 24#64) * 16#64)
  have step15 : ClosedSingle p base input output stop 15 t15 t16 :=
    closed_write b stable15 (MemStable.image rfl imageHere) 15 pc15 .x16 _ (by decide)
      (fun m sameRegs => scalar_15 m (cap + 24#64) 16#64 (show m.regs.get? .x16 = some (cap + 24#64) by
    rw [sameRegs]
    simp (disch := decide) only [t14, t15, writeAdvanced, finishAt, prepared, read_put, read_put_other]) (show m.regs.get? .x5 = some 16#64 by
    rw [sameRegs]
    simp (disch := decide) only [t15, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable16 : Stable p s t16 := stable_write stable15 _ _ _ _ rfl
  have event15 : observe base (siteAt 15) t15 = publicEvent base input output 15 := rfl
  have pc16 : t16.regs.get? .PC = some (sitePC base 16) := by
    rw [← next_pc base 15 16 (by decide)]
    exact read_put _ _ _
  let t17 := writeAdvanced base 16 t16 .x16 fixed
  have step16 : ClosedSingle p base input output stop 16 t16 t17 :=
    closed_write b stable16 (MemStable.image rfl imageHere) 16 pc16 .x16 _ (by decide)
      (fun m sameRegs => scalar_16 m ((cap + 24#64) * 16#64) 264#64 (show m.regs.get? .x16 = some ((cap + 24#64) * 16#64) by
    rw [sameRegs]
    simp (disch := decide) only [t16, writeAdvanced, finishAt, prepared, read_put, read_put_other]) (show m.regs.get? .x15 = some 264#64 by
    rw [sameRegs]
    simp (disch := decide) only [t13, t14, t15, t16, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable17 : Stable p s t17 := stable_write stable16 _ _ _ _ rfl
  have event16 : observe base (siteAt 16) t16 = publicEvent base input output 16 := rfl
  have pc17 : t17.regs.get? .PC = some (sitePC base 17) := by
    rw [← next_pc base 16 17 (by decide)]
    exact read_put _ _ _
  let t18 := writeAdvanced base 17 t17 .x17 (cap * stride)
  have step17 : ClosedSingle p base input output stop 17 t17 t18 :=
    closed_write b stable17 (MemStable.image rfl imageHere) 17 pc17 .x17 _ (by decide)
      (fun m sameRegs => scalar_17 m cap stride (show m.regs.get? .x12 = some cap by
    rw [sameRegs]
    simp (disch := decide) only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, writeAdvanced, finishAt, fallthrough, prepared, read_put, read_put_other]) (show m.regs.get? .x14 = some stride by
    rw [sameRegs]
    simp (disch := decide) only [t12, t13, t14, t15, t16, t17, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable18 : Stable p s t18 := stable_write stable17 _ _ _ _ rfl
  have event17 : observe base (siteAt 17) t17 = publicEvent base input output 17 := rfl
  have pc18 : t18.regs.get? .PC = some (sitePC base 18) := by
    rw [← next_pc base 17 18 (by decide)]
    exact read_put _ _ _
  let t19 := writeAdvanced base 18 t18 .x17 size
  have step18 : ClosedSingle p base input output stop 18 t18 t19 :=
    closed_write b stable18 (MemStable.image rfl imageHere) 18 pc18 .x17 _ (by decide)
      (fun m sameRegs => scalar_18 m (cap * stride) fixed (show m.regs.get? .x17 = some (cap * stride) by
    rw [sameRegs]
    simp (disch := decide) only [t18, writeAdvanced, finishAt, prepared, read_put, read_put_other]) (show m.regs.get? .x16 = some fixed by
    rw [sameRegs]
    simp (disch := decide) only [t17, t18, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable19 : Stable p s t19 := stable_write stable18 _ _ _ _ rfl
  have event18 : observe base (siteAt 18) t18 = publicEvent base input output 18 := rfl
  have pc19 : t19.regs.get? .PC = some (sitePC base 19) := by
    rw [← next_pc base 18 19 (by decide)]
    exact read_put _ _ _
  have image19 : ImageMapped (p.view t19) base := MemStable.image rfl imageHere
  let t20 := stored 19 base (p.physical (fieldAt output 0)) size t19
  have out19 : t19.regs.get? .x11 = some output := (stable19.1.registers .x11 rfl).trans out
  have step19 : ClosedSingle p base input output stop 19 t19 t20 := by
    refine closed_store b stable19 image19 19 0 (.Regidx 17) 0 rfl rfl pc19 out19 size ?_
    intro m sameRegs
    have value : m.regs.get? .x17 = some size := by
      rw [sameRegs]
      simp (disch := decide) only [t19, stored, patch_regs, writeAdvanced,
        finishAt, fallthrough, prepared, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x17 size value]
  have stable20 : Stable p s t20 :=
    (stable_patch b 0 (stable19.put .nextPC (sequentialTarget base 19) rfl) size).put .PC _ rfl
  have image20 : ImageMapped (p.view t20) base := image_patched b 0 image19 size
  have event19 : observe base (siteAt 19) t19 = publicEvent base input output 19 := by
    change Observation.mk (sitePC base 19) (granulesAt (sitePC base 19) (siteAt 19).encoding)
      ((t19.regs.get? .x11).map (· + 0#64)) =
      Observation.mk (sitePC base 19) (granulesAt (sitePC base 19) (siteAt 19).encoding) (some output)
    rw [out19, Option.map_some, BitVec.add_zero]
  have pc20 : t20.regs.get? .PC = some (sitePC base 20) := by
    rw [← next_pc base 19 20 (by decide)]
    exact read_put _ _ _
  let t21 := stored 20 base (p.physical (fieldAt output 1)) cap t20
  have out20 : t20.regs.get? .x11 = some output := (stable20.1.registers .x11 rfl).trans out
  have step20 : ClosedSingle p base input output stop 20 t20 t21 := by
    refine closed_store b stable20 image20 20 1 (.Regidx 12) 8 rfl rfl pc20 out20 cap ?_
    intro m sameRegs
    have value : m.regs.get? .x12 = some cap := by
      rw [sameRegs]
      simp (disch := decide) only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, stored, patch_regs, writeAdvanced,
        finishAt, fallthrough, prepared, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 cap value]
  have stable21 : Stable p s t21 :=
    (stable_patch b 1 (stable20.put .nextPC (sequentialTarget base 20) rfl) cap).put .PC _ rfl
  have image21 : ImageMapped (p.view t21) base := image_patched b 1 image20 cap
  have event20 : observe base (siteAt 20) t20 = publicEvent base input output 20 := by
    change Observation.mk (sitePC base 20) (granulesAt (sitePC base 20) (siteAt 20).encoding)
      ((t20.regs.get? .x11).map (· + 8#64)) =
      Observation.mk (sitePC base 20) (granulesAt (sitePC base 20) (siteAt 20).encoding) (some (output + 8#64))
    rw [out20, Option.map_some]
  have pc21 : t21.regs.get? .PC = some (sitePC base 21) := by
    rw [← next_pc base 20 21 (by decide)]
    exact read_put _ _ _
  let t22 := stored 21 base (p.physical (fieldAt output 2)) rounded t21
  have out21 : t21.regs.get? .x11 = some output := (stable21.1.registers .x11 rfl).trans out
  have step21 : ClosedSingle p base input output stop 21 t21 t22 := by
    refine closed_store b stable21 image21 21 2 (.Regidx 13) 16 rfl rfl pc21 out21 rounded ?_
    intro m sameRegs
    have value : m.regs.get? .x13 = some rounded := by
      rw [sameRegs]
      simp (disch := decide) only [t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, stored, patch_regs, writeAdvanced,
        finishAt, fallthrough, prepared, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 rounded value]
  have stable22 : Stable p s t22 :=
    (stable_patch b 2 (stable21.put .nextPC (sequentialTarget base 21) rfl) rounded).put .PC _ rfl
  have image22 : ImageMapped (p.view t22) base := image_patched b 2 image21 rounded
  have event21 : observe base (siteAt 21) t21 = publicEvent base input output 21 := by
    change Observation.mk (sitePC base 21) (granulesAt (sitePC base 21) (siteAt 21).encoding)
      ((t21.regs.get? .x11).map (· + 16#64)) =
      Observation.mk (sitePC base 21) (granulesAt (sitePC base 21) (siteAt 21).encoding) (some (output + 16#64))
    rw [out21, Option.map_some]
  have pc22 : t22.regs.get? .PC = some (sitePC base 22) := by
    rw [← next_pc base 21 22 (by decide)]
    exact read_put _ _ _
  let t23 := stored 22 base (p.physical (fieldAt output 3)) stride t22
  have out22 : t22.regs.get? .x11 = some output := (stable22.1.registers .x11 rfl).trans out
  have step22 : ClosedSingle p base input output stop 22 t22 t23 := by
    refine closed_store b stable22 image22 22 3 (.Regidx 14) 24 rfl rfl pc22 out22 stride ?_
    intro m sameRegs
    have value : m.regs.get? .x14 = some stride := by
      rw [sameRegs]
      simp (disch := decide) only [t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, stored, patch_regs, writeAdvanced,
        finishAt, fallthrough, prepared, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 stride value]
  have stable23 : Stable p s t23 :=
    (stable_patch b 3 (stable22.put .nextPC (sequentialTarget base 22) rfl) stride).put .PC _ rfl
  have image23 : ImageMapped (p.view t23) base := image_patched b 3 image22 stride
  have event22 : observe base (siteAt 22) t22 = publicEvent base input output 22 := by
    change Observation.mk (sitePC base 22) (granulesAt (sitePC base 22) (siteAt 22).encoding)
      ((t22.regs.get? .x11).map (· + 24#64)) =
      Observation.mk (sitePC base 22) (granulesAt (sitePC base 22) (siteAt 22).encoding) (some (output + 24#64))
    rw [out22, Option.map_some]
  have pc23 : t23.regs.get? .PC = some (sitePC base 23) := by
    rw [← next_pc base 22 23 (by decide)]
    exact read_put _ _ _
  let t24 := stored 23 base (p.physical (fieldAt output 4)) 264#64 t23
  have out23 : t23.regs.get? .x11 = some output := (stable23.1.registers .x11 rfl).trans out
  have step23 : ClosedSingle p base input output stop 23 t23 t24 := by
    refine closed_store b stable23 image23 23 4 (.Regidx 15) 32 rfl rfl pc23 out23 264#64 ?_
    intro m sameRegs
    have value : m.regs.get? .x15 = some 264#64 := by
      rw [sameRegs]
      simp (disch := decide) only [t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, stored, patch_regs, writeAdvanced,
        finishAt, fallthrough, prepared, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 264#64 value]
  have stable24 : Stable p s t24 :=
    (stable_patch b 4 (stable23.put .nextPC (sequentialTarget base 23) rfl) 264#64).put .PC _ rfl
  have image24 : ImageMapped (p.view t24) base := image_patched b 4 image23 264#64
  have event23 : observe base (siteAt 23) t23 = publicEvent base input output 23 := by
    change Observation.mk (sitePC base 23) (granulesAt (sitePC base 23) (siteAt 23).encoding)
      ((t23.regs.get? .x11).map (· + 32#64)) =
      Observation.mk (sitePC base 23) (granulesAt (sitePC base 23) (siteAt 23).encoding) (some (output + 32#64))
    rw [out23, Option.map_some]
  have pc24 : t24.regs.get? .PC = some (sitePC base 24) := by
    rw [← next_pc base 23 24 (by decide)]
    exact read_put _ _ _
  let t25 := stored 24 base (p.physical (fieldAt output 5)) fixed t24
  have out24 : t24.regs.get? .x11 = some output := (stable24.1.registers .x11 rfl).trans out
  have step24 : ClosedSingle p base input output stop 24 t24 t25 := by
    refine closed_store b stable24 image24 24 5 (.Regidx 16) 40 rfl rfl pc24 out24 fixed ?_
    intro m sameRegs
    have value : m.regs.get? .x16 = some fixed := by
      rw [sameRegs]
      simp (disch := decide) only [t17, t18, t19, t20, t21, t22, t23, t24, stored, patch_regs, writeAdvanced,
        finishAt, fallthrough, prepared, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x16 fixed value]
  have stable25 : Stable p s t25 :=
    (stable_patch b 5 (stable24.put .nextPC (sequentialTarget base 24) rfl) fixed).put .PC _ rfl
  have image25 : ImageMapped (p.view t25) base := image_patched b 5 image24 fixed
  have event24 : observe base (siteAt 24) t24 = publicEvent base input output 24 := by
    change Observation.mk (sitePC base 24) (granulesAt (sitePC base 24) (siteAt 24).encoding)
      ((t24.regs.get? .x11).map (· + 40#64)) =
      Observation.mk (sitePC base 24) (granulesAt (sitePC base 24) (siteAt 24).encoding) (some (output + 40#64))
    rw [out24, Option.map_some]
  have pc25 : t25.regs.get? .PC = some (sitePC base 25) := by
    rw [← next_pc base 24 25 (by decide)]
    exact read_put _ _ _
  let t26 := writeAdvanced base 25 t25 .x10 (0#64)
  have step25 : ClosedSingle p base input output stop 25 t25 t26 :=
    closed_write b stable25 image25 25 pc25 .x10 _ (by decide)
      (fun m _ => scalar_25 m)
  have stable26 : Stable p s t26 := stable_write stable25 _ _ _ _ rfl
  have event25 : observe base (siteAt 25) t25 = publicEvent base input output 25 := rfl
  have pc26 : t26.regs.get? .PC = some (sitePC base 26) := by
    rw [← next_pc base 25 26 (by decide)]
    exact read_put _ _ _
  let t27 := jumpAdvanced base 26 t26 stop
  have step26 : ClosedSingle p base input output stop 26 t26 t27 :=
    closed_return b stable26 image25 26 pc26 rfl ((stable26.1.registers .x1 rfl).trans link)
  have stable27 : Stable p s t27 := stable_branch stable26 _ _ _
  have event26 : observe base (siteAt 26) t26 = publicEvent base input output 26 := rfl
  have nonzero : cap.toNat ≠ 0 := fun hz => take2 (BitVec.eq_of_toNat_eq hz)
  have legal : valid params := by
    change 1 ≤ cap.toNat ∧ cap.toNat ≤ 65536 ∧ 4096 ≤ buf.toNat ∧ buf.toNat ≤ 1073741824
    omega
  have result : size = BitVec.ofNat 64 (contextBytes cap.toNat buf.toNat) := by
    have expected := packedSize_eq params legal
    have ordered : size = packedSize params := by
      unfold size fixed stride rounded packedSize
      change cap * (((buf + 7#64) &&& 0xfffffffffffffff8#64) + 32#64) +
        ((cap + 24#64) * 16#64 + 264#64) =
        264#64 + (24#64 + cap) * 16#64 + cap * (32#64 + ((buf + 7#64) &&& 0xfffffffffffffff8#64))
      ac_rfl
    exact ordered.trans expected
  have replay := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons (step13.cons (step14.cons (step15.cons (step16.cons (step17.cons (step18.cons (step19.cons (step20.cons (step21.cons (step22.cons (step23.cons (step24.cons (step25.cons (step26.cons (ClosedExecution.done t27 (read_put _ _ _))))))))))))))))))))))))))))
  refine ⟨t27, ?_, stable27, ?_, ?_⟩
  · unfold publicTrace executionPath
    change ClosedExecution base stop (PeerSafe p base input output) s (List.map _ (if cap = 0#64 then _ else _)) t27
    simpa only [cap, buf, take2, take4, take6, take8, if_false,
      List.map_cons, List.map_nil, event0, event1, event2, event3, event4, event5, event6, event7, event8, event9, event10, event11, event12, event13, event14, event15, event16, event17, event18, event19, event20, event21, event22, event23, event24, event25, event26] using replay
  · change t27.regs.get? .x10 = some (reference params).status
    rw [reference, if_pos legal]
    change t27.regs.get? .x10 = some (0#64)
    simp (disch := decide) only [t27, t26, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · simp only [reference, legal, if_true, t27, t26, t25, t24, t23, t22, t21, t20,
      jumpAdvanced, writeAdvanced, finishAt, stored, prepared, writeLayout]
    rw [result]
    iterate 6 refine patchWord_mem_congr _ _ _ _ ?_
    rfl

end Libp2p.ShellLayout.RISCV64
