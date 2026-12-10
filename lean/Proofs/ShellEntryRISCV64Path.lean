import Proofs.ShellEntryRISCV64Locality
import Proofs.ShellEntryReference
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.ShellEntry.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 13)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem readX11 (s : Machine) (x : Address) (known : s.regs.get? .x11 = some x) :
    (rX_bits (.Regidx 11)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 x known]

private theorem readX13 (s : Machine) (x : Address) (known : s.regs.get? .x13 = some x) :
    (rX_bits (.Regidx 13)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x known]

private theorem readX14 (s : Machine) (x : Address) (known : s.regs.get? .x14 = some x) :
    (rX_bits (.Regidx 14)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 x known]

private theorem readX15 (s : Machine) (x : Address) (known : s.regs.get? .x15 = some x) :
    (rX_bits (.Regidx 15)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 x known]

private theorem low32 (h : Address) : ((h <<< 32) >>> 32) = BitVec.ofNat 64 (index h) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, index,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem finish_call {p : Placement} {s t : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop) (stable : Stable p s t)
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base)
    (link : s.regs.get? .x1 = some stop) (out : s.regs.get? .x12 = some output)
    (atPC : t.regs.get? .PC = some (sitePC base 10))
    (value : Address) (known : t.regs.get? .x14 = some value) :
    ∃ final, ClosedExecution base stop (PeerSafe p base context input output) t
      [publicEvent base context input output 10, publicEvent base context input output 11,
        publicEvent base context input output 12] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) value).mem := by
  let u := stored base (p.physical output) value t
  let v := writeAdvanced base 11 u .x10 0#64
  let final := jumpAdvanced base 12 v stop
  have outT := (stable.1.registers .x12 rfl).trans out
  have step10 : ClosedSingle p base context input output stop 10 t u :=
    closed_store b stable (MemStable.image same imageHere) atPC outT value known
  have event10 : observe base (siteAt 10) t = publicEvent base context input output 10 := by
    change Observation.mk (sitePC base 10) (granulesAt (sitePC base 10) (siteAt 10).encoding)
      (t.regs.get? .x12) = _
    rw [outT]
    rfl
  have stableU : Stable p s u := (stable_patch b (stable.put .nextPC _ rfl) value).put .PC _ rfl
  have imageU : ImageMapped (p.view u) base :=
    image_patched (t := prepared base 10 t) b (MemStable.image same imageHere) value
  have pcU : u.regs.get? .PC = some (sitePC base 11) := by
    rw [← next_pc base 10 11 (by decide)]
    exact read_put _ _ _
  have step11 : ClosedSingle p base context input output stop 11 u v := by
    exact closed_write b stableU imageU 11 pcU .x10 0#64 (by decide) (fun _ _ => rfl)
  have stableV : Stable p s v := stable_write stableU _ _ _ _ rfl
  have pcV : v.regs.get? .PC = some (sitePC base 12) := by
    rw [← next_pc base 11 12 (by decide)]
    exact read_put _ _ _
  have step12 : ClosedSingle p base context input output stop 12 v final :=
    closed_return b stableV imageU 12 pcV rfl ((stableV.1.registers .x1 rfl).trans link)
  have replay := step10.cons (step11.cons (step12.cons (ClosedExecution.done final (read_put _ _ _))))
  rw [event10] at replay
  refine ⟨final, replay, stable_branch stableV _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, v, jumpAdvanced, writeAdvanced, finishAt,
      prepared, read_put, read_put_other]
  · exact patchWord_mem_congr (prepared base 10 t) s _ _ same

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem invoke {p : Placement} {s : Machine} {base context input output stop : Address}
    (b : Boundary p s base context input output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (ctx : s.regs.get? .x10 = some context)
    (arg : s.regs.get? .x11 = some input)
    (out : s.regs.get? .x12 = some output)
    (link : s.regs.get? .x1 = some stop) :
    let params := callParams p s context
    let word := readHandle p s input
    ∃ final, ClosedExecution base stop (PeerSafe p base context input output) s
      (publicTrace base context input output params word) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (reference params word).2).mem := by
  let params := callParams p s context
  let word := readHandle p s input
  let idx := (word <<< 32) >>> 32
  let cap := params.capacity
  let first := mappedBytes (p.view s) (context + 88#64) 8
  let size := mappedBytes (p.view s) (context + 24#64) 8
  have indexNat : idx.toNat = index word := by
    change ((word <<< 32) >>> 32).toNat = _
    rw [low32]
    simp only [BitVec.toNat_ofNat, index]
    omega
  have t0 := Stable.refl p s
  let s1 := writeAdvanced base 0 s .x11 word
  have step0 : ClosedSingle p base context input output stop 0 s s1 :=
    closed_handle b t0 rfl imageHere arg entry
  have stable1 : Stable p s s1 := stable_write t0 _ _ _ _ rfl
  have event0 : observe base (siteAt 0) s = publicEvent base context input output 0 := by
    change Observation.mk (sitePC base 0) (granulesAt (sitePC base 0) (siteAt 0).encoding)
      (s.regs.get? .x11) = _
    rw [arg]
    rfl
  have pc1 : s1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let s2 := writeAdvanced base 1 s1 .x11 (word <<< 32)
  have step1 : ClosedSingle p base context input output stop 1 s1 s2 :=
    closed_write b stable1 imageHere 1 pc1 .x11 _ (by decide) (fun u regs =>
      execute_shift_left u word (by
        rw [regs]
        simp (disch := decide) only [s1, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable2 : Stable p s s2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : s2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let s3 := writeAdvanced base 2 s2 .x11 idx
  have step2 : ClosedSingle p base context input output stop 2 s2 s3 :=
    closed_write b stable2 imageHere 2 pc2 .x11 _ (by decide) (fun u regs =>
      execute_shift_right u (word <<< 32) (by
        rw [regs]
        simp (disch := decide) only [s2, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable3 : Stable p s s3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : s3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  let s4 := writeAdvanced base 3 s3 .x14 0#64
  have step3 : ClosedSingle p base context input output stop 3 s3 s4 :=
    closed_write b stable3 imageHere 3 pc3 .x14 _ (by decide) (fun _ _ => rfl)
  have stable4 : Stable p s s4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : s4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  have ctx4 : s4.regs.get? .x10 = some context := by
    simpa (disch := decide) only [s4, s3, s2, s1, writeAdvanced, finishAt, prepared, read_put_other] using ctx
  let s5 := writeAdvanced base 4 s4 .x13 cap
  have step4 : ClosedSingle p base context input output stop 4 s4 s5 :=
    closed_context_load b stable4 rfl imageHere ctx4 4 pc4 8 InputWord.capacity
      .x13 (.Regidx 13) (fun x => x) (by decide) rfl (fun _ _ => rfl)
  have event4 : observe base (siteAt 4) s4 = publicEvent base context input output 4 := by
    change Observation.mk (sitePC base 4) (granulesAt (sitePC base 4) (siteAt 4).encoding)
      ((s4.regs.get? .x10).map (· + 8#64)) = _
    rw [ctx4]
    rfl
  have stable5 : Stable p s s5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : s5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  have evenAbsent : Sail.BitVec.access (base + 24#64) 0 = 0#1 :=
    Libp2p.VarintLength.RISCV64.aligned_offset base b.even 24 (by decide)
  have readIdx : s5.regs.get? .x11 = some idx := by
    simp (disch := decide) only [s5, s4, s3, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have readCap : s5.regs.get? .x13 = some cap := by
    simp (disch := decide) only [s5, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have choice5 : ClosedSingle p base context input output stop 5 s5
      (if cap.toNat ≤ idx.toNat then jumpAdvanced base 5 s5 (base + 24#64) else fallthrough base 5 s5) :=
    closed_branch b stable5 imageHere 5 pc5 (base + 24#64) (cap.toNat ≤ idx.toNat)
      (fun m regs c => execute_bgeu m (sitePC base 5) idx cap (.Regidx 11) (.Regidx 13) 14
        (base + 24#64) (by rw [regs]; exact (read_put_other s5 .nextPC .PC _ (by decide)).trans pc5)
        (readX11 m idx (by rw [regs]; exact (read_put_other s5 .nextPC .x11 _ (by decide)).trans readIdx))
        (readX13 m cap (by rw [regs]; exact (read_put_other s5 .nextPC .x13 _ (by decide)).trans readCap))
        (by unfold sitePC; rw [BitVec.add_assoc]; rfl) evenAbsent c)
  have event1 : observe base (siteAt 1) s1 = publicEvent base context input output 1 := rfl
  have event2 : observe base (siteAt 2) s2 = publicEvent base context input output 2 := rfl
  have event3 : observe base (siteAt 3) s3 = publicEvent base context input output 3 := rfl
  have event5 : observe base (siteAt 5) s5 = publicEvent base context input output 5 := rfl
  by_cases absent : cap.toNat ≤ idx.toNat
  · let next := jumpAdvanced base 5 s5 (base + 24#64)
    have step5 : ClosedSingle p base context input output stop 5 s5 next := by
      simpa only [absent, if_true] using choice5
    have known : next.regs.get? .x14 = some 0#64 := by
      simp (disch := decide) only [next, s5, s4, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    obtain ⟨final, tail, keep, status, memory⟩ := finish_call b (stable_branch stable5 _ _ _)
      rfl imageHere link out (read_put _ _ _) 0#64 known
    have absentIndex : params.capacity.toNat ≤ index word := by simpa only [indexNat] using absent
    have replay := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons tail)))))
    rw [event0, event1, event2, event3, event4, event5] at replay
    refine ⟨final, ?_, keep, status, ?_⟩
    · change ClosedExecution base stop _ s (publicTrace base context input output params word) final
      simpa only [publicTrace, executionPath, Nat.not_lt.mpr absentIndex, if_false] using replay
    · rw [reference_absent params word absentIndex]
      exact memory
  let s6 := fallthrough base 5 s5
  have step5 : ClosedSingle p base context input output stop 5 s5 s6 := by
    simpa only [absent, if_false] using choice5
  have stable6 : Stable p s s6 := stable_fallthrough stable5 _ _
  have pc6 : s6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  have ctx6 : s6.regs.get? .x10 = some context := by
    simpa (disch := decide) only [s6, s5, fallthrough, writeAdvanced, finishAt, prepared, read_put_other] using ctx4
  let s7 := writeAdvanced base 6 s6 .x13 first
  have step6 : ClosedSingle p base context input output stop 6 s6 s7 :=
    closed_context_load b stable6 rfl imageHere ctx6 6 pc6 88 InputWord.entries
      .x13 (.Regidx 13) (fun x => x) (by decide) rfl (fun _ _ => rfl)
  have event6 : observe base (siteAt 6) s6 = publicEvent base context input output 6 := by
    change Observation.mk (sitePC base 6) (granulesAt (sitePC base 6) (siteAt 6).encoding)
      ((s6.regs.get? .x10).map (· + 88#64)) = _
    rw [ctx6]
    rfl
  have stable7 : Stable p s s7 := stable_write stable6 _ _ _ _ rfl
  have pc7 : s7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  have ctx7 : s7.regs.get? .x10 = some context := by
    simpa (disch := decide) only [s7, writeAdvanced, finishAt, prepared, read_put_other] using ctx6
  let s8 := writeAdvanced base 7 s7 .x15 size
  have step7 : ClosedSingle p base context input output stop 7 s7 s8 :=
    closed_context_load b stable7 rfl imageHere ctx7 7 pc7 24 InputWord.stride
      .x15 (.Regidx 15) (fun x => x) (by decide) rfl (fun _ _ => rfl)
  have event7 : observe base (siteAt 7) s7 = publicEvent base context input output 7 := by
    change Observation.mk (sitePC base 7) (granulesAt (sitePC base 7) (siteAt 7).encoding)
      ((s7.regs.get? .x10).map (· + 24#64)) = _
    rw [ctx7]
    rfl
  have stable8 : Stable p s s8 := stable_write stable7 _ _ _ _ rfl
  have pc8 : s8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  let s9 := writeAdvanced base 8 s8 .x14 (idx * size)
  have step8 : ClosedSingle p base context input output stop 8 s8 s9 := by
    apply closed_write b stable8 imageHere 8 pc8 .x14 _ (by decide)
    intro m regs
    apply Libp2p.ShellSize.RISCV64.execute_multiply (x := idx) (y := size)
    · apply readX11
      rw [regs]
      simpa (disch := decide) only [s8, s7, s6, writeAdvanced, finishAt, fallthrough, prepared, read_put_other] using readIdx
    · apply readX15
      rw [regs]
      simp (disch := decide) only [s8, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable9 : Stable p s s9 := stable_write stable8 _ _ _ _ rfl
  have pc9 : s9.regs.get? .PC = some (sitePC base 9) := by
    rw [← next_pc base 8 9 (by decide)]
    exact read_put _ _ _
  let value := idx * size + first
  let s10 := writeAdvanced base 9 s9 .x14 value
  have step9 : ClosedSingle p base context input output stop 9 s9 s10 := by
    apply closed_write b stable9 imageHere 9 pc9 .x14 value (by decide)
    intro m regs
    apply Libp2p.ShellSize.RISCV64.execute_add (x := idx * size) (y := first)
    · apply readX14
      rw [regs]
      simp (disch := decide) only [s9, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · apply readX13
      rw [regs]
      simp (disch := decide) only [s9, s8, s7, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable10 : Stable p s s10 := stable_write stable9 _ _ _ _ rfl
  have pc10 : s10.regs.get? .PC = some (sitePC base 10) := by
    rw [← next_pc base 9 10 (by decide)]
    exact read_put _ _ _
  have known : s10.regs.get? .x14 = some value := by
    simp (disch := decide) only [s10, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  obtain ⟨final, tail, keep, status, memory⟩ :=
    finish_call b stable10 rfl imageHere link out pc10 value known
  have event8 : observe base (siteAt 8) s8 = publicEvent base context input output 8 := rfl
  have event9 : observe base (siteAt 9) s9 = publicEvent base context input output 9 := rfl
  have replay := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons
    (step6.cons (step7.cons (step8.cons (step9.cons tail)))))))))
  rw [event0, event1, event2, event3, event4, event5, event6, event7, event8, event9] at replay
  have present : index word < params.capacity.toNat := by
    simpa only [indexNat] using Nat.lt_of_not_ge absent
  refine ⟨final, ?_, keep, status, ?_⟩
  · change ClosedExecution base stop _ s (publicTrace base context input output params word) final
    simpa only [publicTrace, executionPath, present, if_true] using replay
  · have merged : value = (reference params word).2 := by
      change idx * size + first = _
      rw [BitVec.add_comm, ← packedOffset_eq params word, packedOffset, if_pos present]
      change first + idx * size = _
      have storedFirst : first = BitVec.ofNat 64 (entries params.capacity.toNat) := b.entriesStored
      have storedSize : size = BitVec.ofNat 64 (stride params.buffer.toNat) := b.strideStored
      rw [storedFirst, storedSize]
      congr 2
      exact low32 word
    rw [← merged]
    exact memory

end Libp2p.ShellEntry.RISCV64
