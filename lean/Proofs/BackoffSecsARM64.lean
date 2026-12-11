import Requirements.BackoffSecsARM64
import Proofs.BackoffSecs
import Proofs.VarintLengthARM64

namespace Libp2p.BackoffSecs.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags ambient)

private theorem atSite {base : BitVec 64} {s next final : State} {trace : List Access}
    (i : Fin 15) (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (access : accessGranted s instructions[i.val])
    {event : Access} (observed : observe s instructions[i.val] = event)
    (evaluated : (program base).evalInst instructions[i.val] s = next)
    (suffix : Retires (program base) trace next final) : Retires (program base) (event :: trace) s final := by
  rw [← observed]
  rw [← evaluated] at suffix
  refine .next (.exec running ?_ ?_ access) suffix
  · rw [pc]
    exact fetch_instruction image i
  · exact List.getElem_mem _

private theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem compare_step (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[10] s =
      (s.setPState (compareFlags (s.readReg64 x4) (s.readReg64 x3))).advancePC := by
  change (s.setPState (compareFlags (s.readReg64 x4) (shift64 (s.readReg64 x3) .LSL 0))).advancePC = _
  rw [show shift64 (s.readReg64 x3) .LSL 0 = s.readReg64 x3 by simp [shift64]]

private theorem select_step (base : BitVec 64) (s : State) (q ms : BitVec 64)
    (value : s.readReg64 x2 = q) (flags : s.pstate = compareFlags (q * 1000#64) ms) :
    (program base).evalInst instructions[11] s =
      (s.writeReg64 x2 (q + (if q * 1000#64 = ms then 0#64 else 1#64))).advancePC := by
  change (s.writeReg64 x2 (if s.pstate.z then s.readReg64 x2 else s.readReg64 x2 + 1#64)).advancePC = _
  rw [flags, compare_z, value]
  by_cases same : q * 1000#64 = ms <;> simp only [same, beq_iff_eq, if_true, if_false, BitVec.add_zero]

private theorem write_loaded {base ptr : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 15) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ ptr + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 ptr v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := Libp2p.VarintLength.ARM64.write64_outside m ptr
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = _ at h0
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = _ at h1
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = _ at h2
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = _ at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem executes (base : BitVec 64) (s : State)
    (entry : s.pc = base) (image : HasImage base s.mem) (running : s.status = .Running)
    (readInput : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeOutput : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 15) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    let result := roundedWord (s.mem.read64 (s.readReg64 .x0))
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = s.mem.write64 (s.readReg64 .x1) result ∧ out.readReg64 .x0 = 0 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5, 4#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let ms := s.mem.read64 (s.readReg64 .x0)
  let q := quotientWord ms
  let result := roundedWord ms
  let s0 := s
  let s1 := (s0.writeReg64 x3 ms).advancePC
  let s2 := (s1.writeReg64 x2 (ms >>> 3)).advancePC
  let s3 := (s2.writeReg64 x4 0xf7cf).advancePC
  let s4 := (s3.writeReg64 x4 0xe353f7cf).advancePC
  let s5 := (s4.writeReg64 x4 0x9ba5e353f7cf).advancePC
  let s6 := (s5.writeReg64 x4 (BitVec.ofNat 64 reciprocal)).advancePC
  let s7 := (s6.writeReg64 x2 (highProduct (ms >>> 3) (BitVec.ofNat 64 reciprocal))).advancePC
  let s8 := (s7.writeReg64 x2 q).advancePC
  let s9 := (s8.writeReg64 x4 1000).advancePC
  let s10 := (s9.writeReg64 x4 (q * 1000#64)).advancePC
  let s11 := (s10.setPState (compareFlags (q * 1000#64) ms)).advancePC
  let s12 := (s11.writeReg64 x2 result).advancePC
  let s13 := (s12.setMem (s.mem.write64 (s.readReg64 .x1) result)).advancePC
  let s14 := (s13.writeReg64 .x0 0).advancePC
  let s15 := s14.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] s0 = s1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 0#64) 8 then _ else _) = _
    simp [BitVec.add_zero, readInput, s1, s0, ms, Memory.readSized, State.writeReg]
  have e1 : (program base).evalInst instructions[1] s1 = s2 := rfl
  have e2 : (program base).evalInst instructions[2] s2 = s3 := rfl
  have e3 : (program base).evalInst instructions[3] s3 = s4 := by
    have merged : ((0xf7cf#64 &&& ~~~(0xffff#64 <<< 16)) ||| (0xe353#64 <<< 16)) = 0xe353f7cf#64 := by
      decide +kernel
    change (s3.writeReg64 x4 _).advancePC = (s3.writeReg64 x4 _).advancePC
    exact congrArg (fun word => (s3.writeReg64 x4 word).advancePC) merged
  have e4 : (program base).evalInst instructions[4] s4 = s5 := by
    have merged : ((0xe353f7cf#64 &&& ~~~(0xffff#64 <<< 32)) ||| (0x9ba5#64 <<< 32)) = 0x9ba5e353f7cf#64 := by
      decide +kernel
    change (s4.writeReg64 x4 _).advancePC = (s4.writeReg64 x4 _).advancePC
    exact congrArg (fun word => (s4.writeReg64 x4 word).advancePC) merged
  have e5 : (program base).evalInst instructions[5] s5 = s6 := by
    have merged : ((0x9ba5e353f7cf#64 &&& ~~~(0xffff#64 <<< 48)) ||| (0x20c4#64 <<< 48)) = 0x20c49ba5e353f7cf#64 := by
      decide +kernel
    change (s5.writeReg64 x4 _).advancePC = (s5.writeReg64 x4 _).advancePC
    exact congrArg (fun word => (s5.writeReg64 x4 word).advancePC) merged
  have e6 : (program base).evalInst instructions[6] s6 = s7 := rfl
  have e7 : (program base).evalInst instructions[7] s7 = s8 := rfl
  have e8 : (program base).evalInst instructions[8] s8 = s9 := rfl
  have e9 : (program base).evalInst instructions[9] s9 = s10 := by
    change (s9.writeReg64 x4 (0#64 + q * 1000#64)).advancePC =
      (s9.writeReg64 x4 (q * 1000#64)).advancePC
    exact congrArg (fun v => (s9.writeReg64 x4 v).advancePC) (BitVec.zero_add _)
  have e10 : (program base).evalInst instructions[10] s10 = s11 :=
    compare_step base s10
  have e11 : (program base).evalInst instructions[11] s11 = s12 :=
    select_step base s11 q ms rfl rfl
  have e12 : (program base).evalInst instructions[12] s12 = s13 := by
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _ else _) = _
    simp only [BitVec.add_zero, writeOutput, Bool.not_true, Bool.false_eq_true, if_false, Memory.writeSized]
    have mem : s12.mem = s.mem := rfl
    have ptr : s12.readReg64 .x1 = s.readReg64 .x1 := rfl
    have value : s12.readReg64 x2 = result := rfl
    rw [mem, ptr, value]
    change (s12.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) result)).advancePC = s13
    rw [BitVec.add_zero]
  have e13 : (program base).evalInst instructions[13] s13 = s14 := rfl
  have e14 : (program base).evalInst instructions[14] s14 = s15 := rfl
  have written := write_loaded result image disjoint
  have g0 : accessGranted s0 instructions[0] := by
    change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true
    rwa [BitVec.add_zero]
  have g12 : accessGranted s12 instructions[12] := by
    change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true
    rwa [BitVec.add_zero]
  have pc0 : s0.pc = base + BitVec.ofNat 64 (4 * 0) := by simpa using entry
  have pc1 : s1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    change s0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : s2.pc = base + BitVec.ofNat 64 (4 * 2) := by
    change s1.pc + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : s3.pc = base + BitVec.ofNat 64 (4 * 3) := by
    change s2.pc + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : s4.pc = base + BitVec.ofNat 64 (4 * 4) := by
    change s3.pc + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : s5.pc = base + BitVec.ofNat 64 (4 * 5) := by
    change s4.pc + 4#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : s6.pc = base + BitVec.ofNat 64 (4 * 6) := by
    change s5.pc + 4#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : s7.pc = base + BitVec.ofNat 64 (4 * 7) := by
    change s6.pc + 4#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : s8.pc = base + BitVec.ofNat 64 (4 * 8) := by
    change s7.pc + 4#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : s9.pc = base + BitVec.ofNat 64 (4 * 9) := by
    change s8.pc + 4#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have pc10 : s10.pc = base + BitVec.ofNat 64 (4 * 10) := by
    change s9.pc + 4#64 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have pc11 : s11.pc = base + BitVec.ofNat 64 (4 * 11) := by
    change s10.pc + 4#64 = _
    rw [pc10, BitVec.add_assoc]
    rfl
  have pc12 : s12.pc = base + BitVec.ofNat 64 (4 * 12) := by
    change s11.pc + 4#64 = _
    rw [pc11, BitVec.add_assoc]
    rfl
  have pc13 : s13.pc = base + BitVec.ofNat 64 (4 * 13) := by
    change s12.pc + 4#64 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have pc14 : s14.pc = base + BitVec.ofNat 64 (4 * 14) := by
    change s13.pc + 4#64 = _
    rw [pc13, BitVec.add_assoc]
    rfl
  have o0 : observe s0 instructions[0] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 0 := by
    change (s0.pc, some (s.readReg64 .x0 + 0#64, 8)) = _
    rw [pc0]
    simp [traceAt]
  have o1 : observe s1 instructions[1] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 1 := by
    change (s1.pc, none) = _
    rw [pc1]
    rfl
  have o2 : observe s2 instructions[2] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 2 := by
    change (s2.pc, none) = _
    rw [pc2]
    rfl
  have o3 : observe s3 instructions[3] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 3 := by
    change (s3.pc, none) = _
    rw [pc3]
    rfl
  have o4 : observe s4 instructions[4] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 4 := by
    change (s4.pc, none) = _
    rw [pc4]
    rfl
  have o5 : observe s5 instructions[5] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 5 := by
    change (s5.pc, none) = _
    rw [pc5]
    rfl
  have o6 : observe s6 instructions[6] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 6 := by
    change (s6.pc, none) = _
    rw [pc6]
    rfl
  have o7 : observe s7 instructions[7] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 7 := by
    change (s7.pc, none) = _
    rw [pc7]
    rfl
  have o8 : observe s8 instructions[8] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 8 := by
    change (s8.pc, none) = _
    rw [pc8]
    rfl
  have o9 : observe s9 instructions[9] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 9 := by
    change (s9.pc, none) = _
    rw [pc9]
    rfl
  have o10 : observe s10 instructions[10] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 10 := by
    change (s10.pc, none) = _
    rw [pc10]
    rfl
  have o11 : observe s11 instructions[11] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 11 := by
    change (s11.pc, none) = _
    rw [pc11]
    rfl
  have o12 : observe s12 instructions[12] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 12 := by
    change (s12.pc, some (s.readReg64 .x1 + 0#64, 8)) = _
    rw [pc12]
    simp [traceAt]
  have o13 : observe s13 instructions[13] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 13 := by
    change (s13.pc, none) = _
    rw [pc13]
    rfl
  have o14 : observe s14 instructions[14] = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) 14 := by
    change (s14.pc, none) = _
    rw [pc14]
    rfl
  refine ⟨s15, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · change Retires (program base) ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map
      (traceAt base (s.readReg64 .x0) (s.readReg64 .x1))) s0 s15
    let events := traceAt base (s.readReg64 .x0) (s.readReg64 .x1)
    have suffix15 : Retires (program base) [] s15 s15 := .done _
    have suffix14 : Retires (program base) ([14].map events) s14 s15 :=
      atSite (s := s14) (next := s15) 14 written running pc14 trivial o14 e14 suffix15
    have suffix13 : Retires (program base) ([13, 14].map events) s13 s15 :=
      atSite (s := s13) (next := s14) 13 written running pc13 trivial o13 e13 suffix14
    have suffix12 : Retires (program base) ([12, 13, 14].map events) s12 s15 :=
      atSite (s := s12) (next := s13) 12 image running pc12 g12 o12 e12 suffix13
    have suffix11 : Retires (program base) ([11, 12, 13, 14].map events) s11 s15 :=
      atSite (s := s11) (next := s12) 11 image running pc11 trivial o11 e11 suffix12
    have suffix10 : Retires (program base) ([10, 11, 12, 13, 14].map events) s10 s15 :=
      atSite (s := s10) (next := s11) 10 image running pc10 trivial o10 e10 suffix11
    have suffix9 : Retires (program base) ([9, 10, 11, 12, 13, 14].map events) s9 s15 :=
      atSite (s := s9) (next := s10) 9 image running pc9 trivial o9 e9 suffix10
    have suffix8 : Retires (program base) ([8, 9, 10, 11, 12, 13, 14].map events) s8 s15 :=
      atSite (s := s8) (next := s9) 8 image running pc8 trivial o8 e8 suffix9
    have suffix7 : Retires (program base) ([7, 8, 9, 10, 11, 12, 13, 14].map events) s7 s15 :=
      atSite (s := s7) (next := s8) 7 image running pc7 trivial o7 e7 suffix8
    have suffix6 : Retires (program base) ([6, 7, 8, 9, 10, 11, 12, 13, 14].map events) s6 s15 :=
      atSite (s := s6) (next := s7) 6 image running pc6 trivial o6 e6 suffix7
    have suffix5 : Retires (program base) ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map events) s5 s15 :=
      atSite (s := s5) (next := s6) 5 image running pc5 trivial o5 e5 suffix6
    have suffix4 : Retires (program base) ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map events) s4 s15 :=
      atSite (s := s4) (next := s5) 4 image running pc4 trivial o4 e4 suffix5
    have suffix3 : Retires (program base) ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map events) s3 s15 :=
      atSite (s := s3) (next := s4) 3 image running pc3 trivial o3 e3 suffix4
    have suffix2 : Retires (program base) ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map events) s2 s15 :=
      atSite (s := s2) (next := s3) 2 image running pc2 trivial o2 e2 suffix3
    have suffix1 : Retires (program base) ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map events) s1 s15 :=
      atSite (s := s1) (next := s2) 1 image running pc1 trivial o1 e1 suffix2
    have suffix0 : Retires (program base) ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map events) s0 s15 :=
      atSite (s := s0) (next := s1) 0 image running pc0 g0 o0 e0 suffix1
    exact suffix0
  · intro i kept
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at kept
    simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0,
      State.setPC, State.setPState, State.advancePC, State.setMem, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, kept.1, kept.2.1, kept.2.2.1, kept.2.2.2]

end Libp2p.BackoffSecs.ARM64
