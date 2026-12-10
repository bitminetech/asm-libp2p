import Proofs.VarintLengthRISCV64Concurrency

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Libp2p.VarintLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- The three entry instructions read the input and initialize the loop. -/
theorem enter_local {p : Placement} {s : Machine} {base address outAddr : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (addressReg : s.regs.get? .x10 = some address)
    (aligned : address.toNat % 8 = 0) (loan : ∃ r ∈ inputs, Span r address 8) :
    ∃ t trace, ClosedReplay base (PeerSafe p base address outAddr) s trace t ∧ trace = entryTrace base address ∧ trace.length = 3 ∧ Frame p output s t ∧
      t.regs.get? .x5 = some (mappedBytes (p.view s) address 8) ∧
      t.regs.get? .x6 = some 1#64 ∧ t.regs.get? .x7 = some 128#64 ∧
      t.regs.get? .PC = some (sitePC base 3) ∧ t.mem = s.mem := by
  let s1 := writeAdvanced base 0 s .x5 (mappedBytes (p.view s) address 8)
  have pointer : (prepared base 0 s).regs.get? .x10 = some address := by
    simpa [prepared, put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert] using addressReg
  obtain ⟨h0, f0⟩ := (Frame.refl p output s).load boundary valid loaded even pc aligned loan pointer
  have pc1 : s1.regs.get? .PC = some (sitePC base 1) := by
    simp [s1, writeAdvanced, prepared, put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width]
  obtain ⟨h1, f1⟩ := f0.initialize boundary valid loaded even pc1
  let s2 := writeAdvanced base 1 s1 .x6 1#64
  have pc2 : s2.regs.get? .PC = some (sitePC base 2) := by
    simp [s2, s1, writeAdvanced, prepared, put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc]
  obtain ⟨h2, f2⟩ := f1.threshold boundary valid loaded even pc2
  have l0 := load_closed (out := outAddr) boundary valid loaded even aligned loan pointer pc
  have l1 := initialize_closed (input := address) (out := outAddr) (boundary.rebase f0.stable) valid (f0.image_preserved boundary loaded) even pc1
  have l2 := threshold_closed (input := address) (out := outAddr) (boundary.rebase f1.stable) valid (f1.image_preserved boundary loaded) even pc2
  let s3 := writeAdvanced base 2 s2 .x7 128#64
  refine ⟨s3, _, (l0.trans l1).trans l2, ?_, by simp, f2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [entryTrace, event, observe, addressReg, s1, s2, writeAdvanced, prepared, put,
      Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, siteAt, sites]
  all_goals simp [s3, s2, s1, writeAdvanced, prepared, put, Discv5.RISCV64.LinuxRAM.put, Placement.view,
    Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel


/-- One continuing iteration executes branch, shift, increment and back edge. -/
theorem Frame.iteration_local {p : Placement} {s t : Machine} {base input outAddr : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value count : Address)
    (pc : t.regs.get? .PC = some (sitePC base 3)) (v : t.regs.get? .x5 = some value)
    (c : t.regs.get? .x6 = some count) (threshold : t.regs.get? .x7 = some 128#64)
    (continued : 128 ≤ value.toNat) :
    ∃ u trace, ClosedReplay base (PeerSafe p base input outAddr) t trace u ∧ trace = iterationTrace base ∧ trace.length = 4 ∧ Frame p output s u ∧
      u.regs.get? .x5 = some (value >>> 7) ∧ u.regs.get? .x6 = some (count + 1#64) ∧
      u.regs.get? .x7 = some 128#64 ∧ u.regs.get? .PC = some (sitePC base 3) ∧ u.mem = t.mem := by
  have notDone : ¬value.toNat < 128 := by omega
  have alignBranch : Sail.BitVec.access (sitePC base 3 + 12#64) 0 = 0#1 := by
    simpa [sitePC, siteAt, sites, BitVec.add_assoc] using aligned_offset base even 22 (by decide)
  have alignBack : Sail.BitVec.access (sitePC base 6 - 10#64) 0 = 0#1 := by
    simpa [sitePC, siteAt, sites, BitVec.sub_eq_add_neg, BitVec.add_assoc] using aligned_offset base even 10 (by decide)
  let t1 := Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.prepared base 3 t) .PC (sequentialTarget base 3)
  have step1 := frame.branch boundary valid loaded even value pc v threshold alignBranch
  simp only [notDone, if_false] at step1
  obtain ⟨h1, f1⟩ := step1
  have pc4 : t1.regs.get? .PC = some (sitePC base 4) := by
    simp [t1, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have v1 : t1.regs.get? .x5 = some value := by
    simpa [t1, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert] using v
  obtain ⟨h2, f2⟩ := f1.shift boundary valid loaded even value pc4 v1
  let t2 := writeAdvanced base 4 t1 .x5 (value >>> 7)
  have pc5 : t2.regs.get? .PC = some (sitePC base 5) := by
    simp [t2, t1, writeAdvanced, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have c2 : t2.regs.get? .x6 = some count := by
    simpa [t2, t1, writeAdvanced, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert] using c
  obtain ⟨h3, f3⟩ := f2.increment boundary valid loaded even count pc5 c2
  let t3 := writeAdvanced base 5 t2 .x6 (count + 1#64)
  have pc6 : t3.regs.get? .PC = some (sitePC base 6) := by
    simp [t3, t2, t1, writeAdvanced, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  obtain ⟨h4, f4⟩ := f3.back boundary valid loaded even pc6 alignBack
  let u := Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.prepared base 6 t3) .nextPC (sitePC base 6 - 10#64)) .PC (sitePC base 6 - 10#64)
  have l1 := branch_closed (input := input) (out := outAddr) (boundary.rebase frame.stable) valid (frame.image_preserved boundary loaded) even value v threshold alignBranch pc
  simp only [notDone, if_false] at l1
  have l2 := shift_closed (input := input) (out := outAddr) (boundary.rebase f1.stable) valid (f1.image_preserved boundary loaded) even value v1 pc4
  have l3 := increment_closed (input := input) (out := outAddr) (boundary.rebase f2.stable) valid (f2.image_preserved boundary loaded) even count c2 pc5
  have l4 := back_closed (input := input) (out := outAddr) (boundary.rebase f3.stable) valid (f3.image_preserved boundary loaded) even alignBack pc6
  refine ⟨u, _, ((l1.trans l2).trans l3).trans l4, ?_, by simp, f4, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [iterationTrace, event, observe, sitePC]
    rfl
  all_goals simp [u, t3, t2, t1, writeAdvanced, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, v, c, threshold] <;> decide +kernel


/-- The terminating branch writes the count, clears status and returns. -/
theorem Frame.finish_local {p : Placement} {s t : Machine} {base input outputAddr target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value count : Address)
    (pc : t.regs.get? .PC = some (sitePC base 3)) (v : t.regs.get? .x5 = some value)
    (c : t.regs.get? .x6 = some count) (threshold : t.regs.get? .x7 = some 128#64)
    (outReg : s.regs.get? .x11 = some outputAddr) (linkReg : s.regs.get? .x1 = some target)
    (alignedOut : outputAddr.toNat % 8 = 0) (alignedLink : Sail.BitVec.access target 0 = 0#1)
    (inside : Span output outputAddr 8) (done : value.toNat < 128) :
    ∃ u trace, ClosedReplay base (PeerSafe p base input outputAddr) t trace u ∧ trace = finishTrace base outputAddr ∧ trace.length = 4 ∧ Frame p output s u ∧
      u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      u.mem = (Libp2p.VarintLength.RISCV64.patchWord t (p.physical outputAddr) count).mem := by
  have alignBranch : Sail.BitVec.access (sitePC base 3 + 12#64) 0 = 0#1 := by
    simpa [sitePC, siteAt, sites, BitVec.add_assoc] using aligned_offset base even 22 (by decide)
  let t1 := Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.put
    (Libp2p.VarintLength.RISCV64.prepared base 3 t) .nextPC (sitePC base 3 + 12#64)) .PC (sitePC base 3 + 12#64)
  have step1 := frame.branch boundary valid loaded even value pc v threshold alignBranch
  simp only [done, if_true] at step1
  obtain ⟨h1, f1⟩ := step1
  have pc7 : t1.regs.get? .PC = some (sitePC base 7) := by
    simp [t1, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put,
      Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, siteAt, sites, BitVec.add_assoc] <;> decide +kernel
  have c1 : t1.regs.get? .x6 = some count := by
    simpa [t1, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put,
      Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert] using c
  have out1 : t1.regs.get? .x11 = some outputAddr := by rw [f1.stable.1.registers .x11 rfl, outReg]
  have ptr : (Libp2p.VarintLength.RISCV64.prepared base 7 t1).regs.get? .x11 = some outputAddr := by
    simpa [Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put,
      Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert] using out1
  obtain ⟨h2, f2⟩ := f1.store boundary valid loaded even count pc7 c1 alignedOut inside ptr
  let t2 := Libp2p.VarintLength.RISCV64.put
    (Libp2p.VarintLength.RISCV64.patchWord (Libp2p.VarintLength.RISCV64.prepared base 7 t1) (p.physical outputAddr) count) .PC (sequentialTarget base 7)
  have pc8 : t2.regs.get? .PC = some (sitePC base 8) := by
    simp [t2, Libp2p.VarintLength.RISCV64.patchWord, patchByte, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put,
      Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  obtain ⟨h3, f3⟩ := f2.zero boundary valid loaded even pc8
  let t3 := writeAdvanced base 8 t2 .x10 0#64
  have pc9 : t3.regs.get? .PC = some (sitePC base 9) := by
    simp [t3, t2, writeAdvanced, Libp2p.VarintLength.RISCV64.patchWord, patchByte, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put,
      Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have link3 : t3.regs.get? .x1 = some target := by rw [f3.stable.1.registers .x1 rfl, linkReg]
  obtain ⟨h4, f4⟩ := f3.return_ boundary valid loaded even target pc9 link3 alignedLink
  let u := Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.put
    (Libp2p.VarintLength.RISCV64.prepared base 9 t3) .nextPC target) .PC target
  have l1 := branch_closed (input := input) (out := outputAddr) (boundary.rebase frame.stable) valid (frame.image_preserved boundary loaded) even value v threshold alignBranch pc
  simp only [done, if_true] at l1
  have l2 := store_closed (input := input) (boundary.rebase f1.stable) valid (f1.image_preserved boundary loaded) even count c1 alignedOut inside ptr pc7
  have l3 := zero_closed (input := input) (out := outputAddr) (boundary.rebase f2.stable) valid (f2.image_preserved boundary loaded) even pc8
  have l4 := return_closed (input := input) (out := outputAddr) (boundary.rebase f3.stable) valid (f3.image_preserved boundary loaded) even target link3 alignedLink pc9
  refine ⟨u, _, ((l1.trans l2).trans l3).trans l4, ?_, by simp, f4, ?_, ?_, ?_⟩
  · simp only [finishTrace, event, observe, sitePC]
    simp only [List.cons_append, List.nil_append]
    congr 2
    congr 1
  · simp [u, t3, t2, t1, writeAdvanced, Libp2p.VarintLength.RISCV64.patchWord, patchByte,
      Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  · simp [u, t3, t2, t1, writeAdvanced, Libp2p.VarintLength.RISCV64.patchWord, patchByte,
      Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  · have same := patchWord_mem_congr (Libp2p.VarintLength.RISCV64.prepared base 7 t1) t (p.physical outputAddr) count (by
      simp [t1, Libp2p.VarintLength.RISCV64.prepared, Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put])
    simpa [u, t3, t2, writeAdvanced, Libp2p.VarintLength.RISCV64.prepared,
      Libp2p.VarintLength.RISCV64.put, Discv5.RISCV64.LinuxRAM.put] using same


/-- A bounded loop of fetched Sail instructions computes the encoded length. -/
theorem Frame.loop_local (fuel : Nat) {p : Placement} {s t : Machine} {base input outputAddr target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value count : Address)
    (positive : 0 < fuel) (bound : value.toNat < 128 ^ fuel)
    (pc : t.regs.get? .PC = some (sitePC base 3)) (v : t.regs.get? .x5 = some value)
    (c : t.regs.get? .x6 = some count) (threshold : t.regs.get? .x7 = some 128#64)
    (outReg : s.regs.get? .x11 = some outputAddr) (linkReg : s.regs.get? .x1 = some target)
    (alignedOut : outputAddr.toNat % 8 = 0) (alignedLink : Sail.BitVec.access target 0 = 0#1)
    (inside : Span output outputAddr 8) :
    ∃ u trace, ClosedReplay base (PeerSafe p base input outputAddr) t trace u ∧
      trace = (List.replicate (lengthAux value.toNat fuel - 1) (iterationTrace base)).flatten ++ finishTrace base outputAddr ∧
      trace.length ≤ 4 * fuel ∧ Frame p output s u ∧
      u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      u.mem = (Libp2p.VarintLength.RISCV64.patchWord t (p.physical outputAddr)
        (count + BitVec.ofNat 64 (lengthAux value.toNat fuel - 1))).mem := by
  induction fuel generalizing t value count with
  | zero => omega
  | succ fuel ih =>
    by_cases done : value.toNat < 128
    · obtain ⟨u, trace, replay, traceEq, size, result, status, ret, memory⟩ :=
        frame.finish_local (input := input) boundary valid loaded even value count pc v c threshold outReg linkReg alignedOut alignedLink inside done
      refine ⟨u, trace, replay, ?_, by omega, result, status, ret, ?_⟩
      · simpa [lengthAux, done] using traceEq
      simpa [lengthAux, done] using memory
    · have more : 128 ≤ value.toNat := by omega
      obtain ⟨next, firstTrace, first, firstEq, firstSize, nextFrame, nextV, nextC, nextThreshold, nextPC, nextMem⟩ :=
        frame.iteration_local (input := input) (outAddr := outputAddr) boundary valid loaded even value count pc v c threshold more
      have reduced : (value >>> 7).toNat = value.toNat / 128 := by
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have positiveFuel : 0 < fuel := by
        cases fuel with
        | zero => simp at bound; omega
        | succ n => omega
      have smaller : (value >>> 7).toNat < 128 ^ fuel := by
        rw [reduced]
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).2
        simpa [Nat.pow_succ, Nat.mul_comm] using bound
      obtain ⟨u, tailTrace, tail, tailEq, tailSize, finalFrame, status, ret, memory⟩ :=
        ih nextFrame (value >>> 7) (count + 1#64) positiveFuel smaller nextPC nextV nextC nextThreshold
      refine ⟨u, firstTrace ++ tailTrace, first.trans tail, ?_, by simp [firstSize]; omega, finalFrame, status, ret, ?_⟩
      · rw [firstEq, tailEq, reduced]
        have pos := lengthAux_pos fuel (value.toNat / 128) positiveFuel
        cases h : lengthAux (value.toNat / 128) fuel with
        | zero => simp [h] at pos
        | succ n => simp [lengthAux, done, h, List.replicate_succ, List.append_assoc]
      rw [memory]
      have pos := lengthAux_pos fuel (value.toNat / 128) positiveFuel
      have arith : 1 + lengthAux (value.toNat / 128) fuel - 1 =
          1 + (lengthAux (value.toNat / 128) fuel - 1) := by omega
      have values : count + 1#64 + BitVec.ofNat 64 (lengthAux (value >>> 7).toNat fuel - 1) =
          count + BitVec.ofNat 64 (lengthAux value.toNat (fuel + 1) - 1) := by
        rw [reduced]
        simp only [lengthAux, done, if_false, arith, BitVec.ofNat_add]
        simp [BitVec.add_assoc]
      rw [values]
      exact patchWord_mem_congr next t (p.physical outputAddr) _ nextMem


/-- Full fetched RISC-V invocation refines the pinned EthLib reference. -/
theorem invoke_local {p : Placement} {s : Machine} {base input outputAddr target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (inputReg : s.regs.get? .x10 = some input) (outReg : s.regs.get? .x11 = some outputAddr)
    (linkReg : s.regs.get? .x1 = some target) (alignedInput : input.toNat % 8 = 0)
    (alignedOut : outputAddr.toNat % 8 = 0) (alignedLink : Sail.BitVec.access target 0 = 0#1)
    (loan : ∃ r ∈ inputs, Span r input 8) (inside : Span output outputAddr 8) :
    ∃ u trace, ClosedReplay base (PeerSafe p base input outputAddr) s trace u ∧
      trace = callTrace base input outputAddr (mappedBytes (p.view s) input 8) ∧
      trace.length ≤ 43 ∧ Frame p output s u ∧
      u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      u.mem = (patchWord s (p.physical outputAddr) (BitVec.ofNat 64
        (reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))))).mem := by
  let value := mappedBytes (p.view s) input 8
  have bound : value.toNat < 128 ^ 10 := by
    have range := value.isLt
    omega
  obtain ⟨t, headTrace, entryRun, headEq, headSize, frame, v, c, threshold, loopPC, mem⟩ :=
    enter_local (outAddr := outputAddr) boundary valid loaded even pc inputReg alignedInput loan
  obtain ⟨u, tail, body, tailEq, tailSize, finalFrame, status, ret, result⟩ :=
    frame.loop_local (input := input) 10 boundary valid loaded even value 1#64 (by decide) bound loopPC v c threshold
      outReg linkReg alignedOut alignedLink inside
  refine ⟨u, headTrace ++ tail, entryRun.trans body, ?_, by simp [headSize]; omega, finalFrame, status, ret, ?_⟩
  · rw [headEq, tailEq]
    simp [callTrace, reference_eq_lengthAux, value, List.append_assoc]
  rw [result]
  rw [reference_eq_lengthAux]
  have pos := lengthAux_pos 10 value.toNat (by decide)
  have arith : 1 + (lengthAux value.toNat 10 - 1) = lengthAux value.toNat 10 := by omega
  have count : 1#64 + BitVec.ofNat 64 (lengthAux value.toNat 10 - 1) =
      BitVec.ofNat 64 (lengthAux value.toNat 10) := by
    rw [← BitVec.ofNat_add, arith]
  rw [count]
  exact patchWord_mem_congr t s (p.physical outputAddr) _ mem


/-- The actual invocation tolerates every finite schedule of disjoint peer writes. -/
theorem invoke_scheduled {p : Placement} {s : Machine} {base input outputAddr target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (inputReg : s.regs.get? .x10 = some input) (outReg : s.regs.get? .x11 = some outputAddr)
    (linkReg : s.regs.get? .x1 = some target) (alignedInput : input.toNat % 8 = 0)
    (alignedOut : outputAddr.toNat % 8 = 0) (alignedLink : Sail.BitVec.access target 0 = 0#1)
    (loan : ∃ r ∈ inputs, Span r input 8) (inside : Span output outputAddr 8)
    (slots : List (List (Address × BitVec 8)))
    (size : slots.length = (callTrace base input outputAddr (mappedBytes (p.view s) input 8)).length + 1)
    (safe : ∀ w ∈ slots.flatten, PeerSafe p base input outputAddr w.1) :
    ∃ u, Interleaves base (PeerSafe p base input outputAddr) s
      (callTrace base input outputAddr (mappedBytes (p.view s) input 8)) u ∧
      u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      ∀ i < 8, (p.view u).byteAt (outputAddr + BitVec.ofNat 64 i) =
        ((BitVec.ofNat 64 (reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8)))) >>> (8 * i)).setWidth 8 := by
  obtain ⟨u, trace, run, traceEq, bound, frame, status, ret, memory⟩ :=
    invoke_local boundary valid loaded even pc inputReg outReg linkReg alignedInput alignedOut alignedLink loan inside
  have slotSize : slots.length = trace.length + 1 := by simpa [traceEq] using size
  have schedule := run.schedule slots slotSize safe
  refine ⟨applyPeerWrites u slots.flatten, ?_, ?_, ?_, ?_⟩
  · simpa [traceEq] using schedule
  · simpa [applyPeerWrites_regs] using status
  · simpa [applyPeerWrites_regs] using ret
  · intro i hi
    have apart : ∀ w ∈ slots.flatten, ∀ j < 1,
        p.physical ((outputAddr + BitVec.ofNat 64 i) + BitVec.ofNat 64 j) ≠ w.1 := by
      intro w member j hj
      have jzero : j = 0 := by omega
      subst j
      simpa only [BitVec.add_zero] using (show p.physical (outputAddr + BitVec.ofNat 64 i) ≠ w.1 from by
        rw [boundary.contiguousOutput outputAddr inside i hi]
        exact ((safe w member).2.2.2 i hi).symm)
    have unchanged := mappedBytes_peers p u (outputAddr + BitVec.ofNat 64 i) 1 slots.flatten apart
    have byte := output_byte boundary inside _ memory i hi
    simpa [mappedBytes] using unchanged.trans byte

end Libp2p.VarintLength.RISCV64
