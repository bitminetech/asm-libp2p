import Requirements.McTailARM64
import Proofs.ShellSizeARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.McTail.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient write64_outside)
open Libp2p.ShellSize.ARM64 (load move madd store ret)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 18) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned, by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

private theorem preserve_code {base : BitVec 64} {s : State} (entry : Entry base s)
    {m : Memory} (loaded : HasImage base m) (part : Fin 2) (v : BitVec 64) :
    HasImage base (m.write64 (output s + BitVec.ofNat 64 (8 * part.val)) v) := by
  apply write64_loaded v loaded
  intro i j k
  let pos : Fin 72 := ⟨4 * i.val + j.val, by omega⟩
  let out : Fin 16 := ⟨8 * part.val + k.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate out pos)
  simpa [pos, out, output, BitVec.ofNat_add, BitVec.add_assoc] using apart

theorem storeAt (base : Addr) (s : State) (r : Reg) (off : Addr)
    (grant : s.mem.canWrite (output s + off) 8 = true) :
    (program base).evalInst (.str .X64 r (.Offset .x1 off)) s =
      (s.setMem (s.mem.write64 (output s + off) (s.readReg64 r))).advancePC := by
  change (if !s.mem.canWrite (output s + off) 8 then _ else _) = _
  simp only [grant, Bool.not_true, Bool.false_eq_true, if_false]
  rfl

private theorem retireAt {base : BitVec 64} {s : State} (i : Fin 18)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst instructions[i.val]! s) := by
  apply Step.exec running
  rw [pc]
  have bound : i.val < instructions.length := i.isLt
  simpa only [getElem!_pos instructions i.val bound] using fetch_instruction loaded i

private theorem observeAt {base state output : BitVec 64} {s : State} (i : Fin 18)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val]!)
    (event : observe s instructions[i.val]! = eventAt base state output i.val) :
    ObservedStep (program base) s ((program base).evalInst instructions[i.val]! s)
      (eventAt base state output i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at grant ⊢
  apply ObservedStep.exec running _ (List.getElem_mem bound) grant
  rw [pc]
  exact fetch_instruction loaded i


private theorem sub_value (a b : Addr) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem add_word (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ final, StepsN (program base) 18 s final ∧ Retires (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5, 4#5, 5#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let delta := headWord s - usedWord s
  let adjustment := signMask delta &&& countWord s
  let row := delta + adjustment
  let byteOffset := row * strideWord s + entriesWord s
  have pair : (byteOffset &&& signMask (-usedWord s), row &&& signMask (-usedWord s)) =
      (resultOffset s, resultIndex s) :=
    scalarResult_eq _ _ _ _ _ entry.layout.table.countBound entry.layout.headBound entry.layout.usedBound
  have sameOffset := congrArg Prod.fst pair
  have sameIndex := congrArg Prod.snd pair
  dsimp only at sameOffset sameIndex
  let a0 := s
  let a1 := (a0.writeReg64 x2 (usedWord s)).advancePC
  let a2 := (a1.writeReg64 x3 (headWord s)).advancePC
  let a3 := (a2.writeReg64 x4 (countWord s)).advancePC
  let a4 := (a3.writeReg64 x3 delta).advancePC
  let a5 := (a4.writeReg64 x5 (signMask delta)).advancePC
  let a6 := (a5.writeReg64 x5 adjustment).advancePC
  let a7 := (a6.writeReg64 x3 row).advancePC
  let a8 := (a7.writeReg64 x4 (entriesWord s)).advancePC
  let a9 := (a8.writeReg64 x5 (strideWord s)).advancePC
  let a10 := (a9.writeReg64 x4 byteOffset).advancePC
  let a11 := (a10.writeReg64 x2 (-usedWord s)).advancePC
  let a12 := (a11.writeReg64 x2 (signMask (-usedWord s))).advancePC
  let a13 := (a12.writeReg64 x4 (resultOffset s)).advancePC
  let a14 := (a13.writeReg64 x3 (resultIndex s)).advancePC
  let writtenOffset := s.mem.write64 (output s) (resultOffset s)
  let a15 := (a14.setMem writtenOffset).advancePC
  let a16 := (a15.setMem (referenceMemory s)).advancePC
  let a17 := (a16.writeReg64 .x0 0).advancePC
  let a18 := a17.setPC (s.readReg64 .lr)
  have h0 : (program base).evalInst instructions[0]! a0 = a1 :=
    load base a0 x2 1552 entry.usedReadable
  have h1 : (program base).evalInst instructions[1]! a1 = a2 :=
    load base a1 x3 1544 entry.headReadable
  have h2 : (program base).evalInst instructions[2]! a2 = a3 :=
    load base a2 x4 1400 entry.countReadable
  have h3 : (program base).evalInst instructions[3]! a3 = a4 := by
    change (a3.writeReg64 x3 (AddWithCarry64 (headWord s) (~~~(usedWord s <<< (0 : Nat))) true).1).advancePC = _
    rw [BitVec.shiftLeft_zero, sub_value]
  have h4 : (program base).evalInst instructions[4]! a4 = a5 := by
    rfl
  have h5 : (program base).evalInst instructions[5]! a5 = a6 := by
    change (a5.writeReg64 x5 (signMask delta &&& (countWord s <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]
  have h6 : (program base).evalInst instructions[6]! a6 = a7 := by
    change (a6.writeReg64 x3 (AddWithCarry64 delta (adjustment <<< (0 : Nat)) false).1).advancePC = _
    rw [BitVec.shiftLeft_zero, add_word]
  have h7 : (program base).evalInst instructions[7]! a7 = a8 :=
    load base a7 x4 1392 entry.entriesReadable
  have h8 : (program base).evalInst instructions[8]! a8 = a9 :=
    load base a8 x5 1416 entry.strideReadable
  have h9 : (program base).evalInst instructions[9]! a9 = a10 := by
    change (a9.writeReg64 x4 (entriesWord s + row * strideWord s)).advancePC = _
    rw [BitVec.add_comm]
  have h10 : (program base).evalInst instructions[10]! a10 = a11 := by
    change (a10.writeReg64 x2 (AddWithCarry64 0 (~~~(usedWord s <<< (0 : Nat))) true).1).advancePC = _
    rw [BitVec.shiftLeft_zero, sub_value]
    change (a10.writeReg64 x2 (0#64 - usedWord s)).advancePC = _
    rw [BitVec.zero_sub]
  have h11 : (program base).evalInst instructions[11]! a11 = a12 := rfl
  have h12 : (program base).evalInst instructions[12]! a12 = a13 := by
    change (a12.writeReg64 x4 (byteOffset &&& (signMask (-usedWord s) <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero, sameOffset]
  have h13 : (program base).evalInst instructions[13]! a13 = a14 := by
    change (a13.writeReg64 x3 (row &&& (signMask (-usedWord s) <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero, sameIndex]
  have h14 : (program base).evalInst instructions[14]! a14 = a15 :=
    store base a14 x4 .x1 (by decide) entry.outputWritable
  have second : writtenOffset.canWrite (output s + 8) 8 = true := by
    simpa only [writtenOffset, Memory.canWrite, Memory.write64,
      Libp2p.VarintLength.ARM64.write8_allPerm] using entry.indexWritable
  have h15 : (program base).evalInst instructions[15]! a15 = a16 :=
    storeAt base a15 x3 8 second
  have h16 : (program base).evalInst instructions[16]! a16 = a17 := rfl
  have h17 : (program base).evalInst instructions[17]! a17 = a18 := rfl
  have firstImage : HasImage base writtenOffset := by
    simpa [writtenOffset] using preserve_code entry entry.loaded 0 (resultOffset s)
  have secondImage : HasImage base (referenceMemory s) :=
    preserve_code entry firstImage 1 (resultIndex s)
  have pc0 : a0.pc = base + BitVec.ofNat 64 (4 * 0) := by simpa using entry.pc
  have pc1 : a1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    change a0.pc + 4 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.pc = base + BitVec.ofNat 64 (4 * 2) := by
    change a1.pc + 4 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.pc = base + BitVec.ofNat 64 (4 * 3) := by
    change a2.pc + 4 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.pc = base + BitVec.ofNat 64 (4 * 4) := by
    change a3.pc + 4 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.pc = base + BitVec.ofNat 64 (4 * 5) := by
    change a4.pc + 4 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.pc = base + BitVec.ofNat 64 (4 * 6) := by
    change a5.pc + 4 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : a7.pc = base + BitVec.ofNat 64 (4 * 7) := by
    change a6.pc + 4 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : a8.pc = base + BitVec.ofNat 64 (4 * 8) := by
    change a7.pc + 4 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : a9.pc = base + BitVec.ofNat 64 (4 * 9) := by
    change a8.pc + 4 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have pc10 : a10.pc = base + BitVec.ofNat 64 (4 * 10) := by
    change a9.pc + 4 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have pc11 : a11.pc = base + BitVec.ofNat 64 (4 * 11) := by
    change a10.pc + 4 = _
    rw [pc10, BitVec.add_assoc]
    rfl
  have pc12 : a12.pc = base + BitVec.ofNat 64 (4 * 12) := by
    change a11.pc + 4 = _
    rw [pc11, BitVec.add_assoc]
    rfl
  have pc13 : a13.pc = base + BitVec.ofNat 64 (4 * 13) := by
    change a12.pc + 4 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have pc14 : a14.pc = base + BitVec.ofNat 64 (4 * 14) := by
    change a13.pc + 4 = _
    rw [pc13, BitVec.add_assoc]
    rfl
  have pc15 : a15.pc = base + BitVec.ofNat 64 (4 * 15) := by
    change a14.pc + 4 = _
    rw [pc14, BitVec.add_assoc]
    rfl
  have pc16 : a16.pc = base + BitVec.ofNat 64 (4 * 16) := by
    change a15.pc + 4 = _
    rw [pc15, BitVec.add_assoc]
    rfl
  have pc17 : a17.pc = base + BitVec.ofNat 64 (4 * 17) := by
    change a16.pc + 4 = _
    rw [pc16, BitVec.add_assoc]
    rfl
  have step0 : Step (program base) a0 a1 := by
    rw [← h0]
    exact retireAt 0 entry.loaded entry.running pc0
  have obs0 : ObservedStep (program base) a0 a1
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 0) := by
    rw [← h0]
    refine observeAt 0 entry.loaded entry.running pc0 ?_ ?_
    · exact entry.usedReadable
    · change (a0.pc, some (field s usedField, 8)) = _
      rw [pc0]
      rfl
  have step1 : Step (program base) a1 a2 := by
    rw [← h1]
    exact retireAt 1 entry.loaded entry.running pc1
  have obs1 : ObservedStep (program base) a1 a2
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 1) := by
    rw [← h1]
    refine observeAt 1 entry.loaded entry.running pc1 ?_ ?_
    · exact entry.headReadable
    · change (a1.pc, some (field s headField, 8)) = _
      rw [pc1]
      rfl
  have step2 : Step (program base) a2 a3 := by
    rw [← h2]
    exact retireAt 2 entry.loaded entry.running pc2
  have obs2 : ObservedStep (program base) a2 a3
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 2) := by
    rw [← h2]
    refine observeAt 2 entry.loaded entry.running pc2 ?_ ?_
    · exact entry.countReadable
    · change (a2.pc, some (field s capacityField, 8)) = _
      rw [pc2]
      rfl
  have step3 : Step (program base) a3 a4 := by
    rw [← h3]
    exact retireAt 3 entry.loaded entry.running pc3
  have obs3 : ObservedStep (program base) a3 a4
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 3) := by
    rw [← h3]
    refine observeAt 3 entry.loaded entry.running pc3 ?_ ?_
    · exact trivial
    · change (a3.pc, none) = _
      rw [pc3]
      rfl
  have step4 : Step (program base) a4 a5 := by
    rw [← h4]
    exact retireAt 4 entry.loaded entry.running pc4
  have obs4 : ObservedStep (program base) a4 a5
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 4) := by
    rw [← h4]
    refine observeAt 4 entry.loaded entry.running pc4 ?_ ?_
    · exact trivial
    · change (a4.pc, none) = _
      rw [pc4]
      rfl
  have step5 : Step (program base) a5 a6 := by
    rw [← h5]
    exact retireAt 5 entry.loaded entry.running pc5
  have obs5 : ObservedStep (program base) a5 a6
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 5) := by
    rw [← h5]
    refine observeAt 5 entry.loaded entry.running pc5 ?_ ?_
    · exact trivial
    · change (a5.pc, none) = _
      rw [pc5]
      rfl
  have step6 : Step (program base) a6 a7 := by
    rw [← h6]
    exact retireAt 6 entry.loaded entry.running pc6
  have obs6 : ObservedStep (program base) a6 a7
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 6) := by
    rw [← h6]
    refine observeAt 6 entry.loaded entry.running pc6 ?_ ?_
    · exact trivial
    · change (a6.pc, none) = _
      rw [pc6]
      rfl
  have step7 : Step (program base) a7 a8 := by
    rw [← h7]
    exact retireAt 7 entry.loaded entry.running pc7
  have obs7 : ObservedStep (program base) a7 a8
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 7) := by
    rw [← h7]
    refine observeAt 7 entry.loaded entry.running pc7 ?_ ?_
    · exact entry.entriesReadable
    · change (a7.pc, some (field s entriesField, 8)) = _
      rw [pc7]
      rfl
  have step8 : Step (program base) a8 a9 := by
    rw [← h8]
    exact retireAt 8 entry.loaded entry.running pc8
  have obs8 : ObservedStep (program base) a8 a9
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 8) := by
    rw [← h8]
    refine observeAt 8 entry.loaded entry.running pc8 ?_ ?_
    · exact entry.strideReadable
    · change (a8.pc, some (field s strideField, 8)) = _
      rw [pc8]
      rfl
  have step9 : Step (program base) a9 a10 := by
    rw [← h9]
    exact retireAt 9 entry.loaded entry.running pc9
  have obs9 : ObservedStep (program base) a9 a10
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 9) := by
    rw [← h9]
    refine observeAt 9 entry.loaded entry.running pc9 ?_ ?_
    · exact trivial
    · change (a9.pc, none) = _
      rw [pc9]
      rfl
  have step10 : Step (program base) a10 a11 := by
    rw [← h10]
    exact retireAt 10 entry.loaded entry.running pc10
  have obs10 : ObservedStep (program base) a10 a11
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 10) := by
    rw [← h10]
    refine observeAt 10 entry.loaded entry.running pc10 ?_ ?_
    · exact trivial
    · change (a10.pc, none) = _
      rw [pc10]
      rfl
  have step11 : Step (program base) a11 a12 := by
    rw [← h11]
    exact retireAt 11 entry.loaded entry.running pc11
  have obs11 : ObservedStep (program base) a11 a12
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 11) := by
    rw [← h11]
    refine observeAt 11 entry.loaded entry.running pc11 ?_ ?_
    · exact trivial
    · change (a11.pc, none) = _
      rw [pc11]
      rfl
  have step12 : Step (program base) a12 a13 := by
    rw [← h12]
    exact retireAt 12 entry.loaded entry.running pc12
  have obs12 : ObservedStep (program base) a12 a13
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 12) := by
    rw [← h12]
    refine observeAt 12 entry.loaded entry.running pc12 ?_ ?_
    · exact trivial
    · change (a12.pc, none) = _
      rw [pc12]
      rfl
  have step13 : Step (program base) a13 a14 := by
    rw [← h13]
    exact retireAt 13 entry.loaded entry.running pc13
  have obs13 : ObservedStep (program base) a13 a14
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 13) := by
    rw [← h13]
    refine observeAt 13 entry.loaded entry.running pc13 ?_ ?_
    · exact trivial
    · change (a13.pc, none) = _
      rw [pc13]
      rfl
  have step14 : Step (program base) a14 a15 := by
    rw [← h14]
    exact retireAt 14 entry.loaded entry.running pc14
  have obs14 : ObservedStep (program base) a14 a15
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 14) := by
    rw [← h14]
    refine observeAt 14 entry.loaded entry.running pc14 ?_ ?_
    · change s.mem.canWrite (output s + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.outputWritable
    · change (a14.pc, some (output s + 0, 8)) = _
      rw [pc14]
      simp [eventAt, output] <;> rfl
  have step15 : Step (program base) a15 a16 := by
    rw [← h15]
    exact retireAt 15 firstImage entry.running pc15
  have obs15 : ObservedStep (program base) a15 a16
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 15) := by
    rw [← h15]
    refine observeAt 15 firstImage entry.running pc15 ?_ ?_
    · exact second
    · change (a15.pc, some (output s + 8, 8)) = _
      rw [pc15]
      rfl
  have step16 : Step (program base) a16 a17 := by
    rw [← h16]
    exact retireAt 16 secondImage entry.running pc16
  have obs16 : ObservedStep (program base) a16 a17
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 16) := by
    rw [← h16]
    refine observeAt 16 secondImage entry.running pc16 ?_ ?_
    · exact trivial
    · change (a16.pc, none) = _
      rw [pc16]
      rfl
  have step17 : Step (program base) a17 a18 := by
    rw [← h17]
    exact retireAt 17 secondImage entry.running pc17
  have obs17 : ObservedStep (program base) a17 a18
      (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) 17) := by
    rw [← h17]
    refine observeAt 17 secondImage entry.running pc17 ?_ ?_
    · exact trivial
    · change (a17.pc, none) = _
      rw [pc17]
      rfl
  refine ⟨a18, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact .step step0 <| .step step1 <| .step step2 <| .step step3 <| .step step4 <| .step step5 <| .step step6 <| .step step7 <| .step step8 <| .step step9 <| .step step10 <| .step step11 <| .step step12 <| .step step13 <| .step step14 <| .step step15 <| .step step16 <| .step step17 <| .refl _
  · exact .next obs0 <| .next obs1 <| .next obs2 <| .next obs3 <| .next obs4 <| .next obs5 <| .next obs6 <| .next obs7 <| .next obs8 <| .next obs9 <| .next obs10 <| .next obs11 <| .next obs12 <| .next obs13 <| .next obs14 <| .next obs15 <| .next obs16 <| .next obs17 <| .done _
  · intro i keep
    have k0 : i ≠ 0#5 := by simp_all
    have k2 : i ≠ 2#5 := by simp_all
    have k3 : i ≠ 3#5 := by simp_all
    have k4 : i ≠ 4#5 := by simp_all
    have k5 : i ≠ 5#5 := by simp_all
    simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0,
      x2, x3, x4, x5, Reg.x0, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
      State.setMem, RegFile.read, RegFile.write, k0, k2, k3, k4, k5,
      Ne.symm k0, Ne.symm k2, Ne.symm k3, Ne.symm k4, Ne.symm k5]

end Libp2p.McTail.ARM64
