import Requirements.QuicNeedARM64
import Proofs.VarintLengthARM64

namespace Libp2p.QuicNeed.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags ambient)

abbrev x2 : Reg := .gpr 2
abbrev x9 : Reg := .gpr 9

theorem atSite {base : BitVec 64} {s next final : State} {trace : List Access}
    (i : Fin 27) (image : HasImage base s.mem) (running : s.status = .Running)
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

private theorem write_loaded {base ptr : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 27) (j : Fin 4) (k : Fin 8),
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

private theorem canReadDrop (memory : Memory) (address : Addr) (offset width length : Nat)
    (within : offset + width ≤ length) (readable : memory.canRead address length = true) :
    memory.canRead (address + BitVec.ofNat 64 offset) width = true := by
  induction offset generalizing address length with
  | zero =>
    change memory.canRead (address + 0#64) width = true
    rw [BitVec.add_zero]
    induction width generalizing address length with
    | zero => rfl
    | succ width ih =>
      cases length with
      | zero => omega
      | succ length =>
        have both := Bool.and_eq_true_iff.mp readable
        have perm := Bool.and_eq_true_iff.mp both.1
        have lazy := Bool.and_eq_true_iff.mp both.2
        have next : memory.canRead (address + 1) length = true :=
          Bool.and_eq_true_iff.mpr ⟨perm.2, lazy.2⟩
        have front := Bool.and_eq_true_iff.mp (ih (address + 1) length (by omega) next)
        exact Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨perm.1, front.1⟩, Bool.and_eq_true_iff.mpr ⟨lazy.1, front.2⟩⟩
  | succ offset ih =>
    cases length with
    | zero => omega
    | succ length =>
      have both := Bool.and_eq_true_iff.mp readable
      have next : memory.canRead (address + 1) length = true :=
        Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp both.1).2, (Bool.and_eq_true_iff.mp both.2).2⟩
      have shifted := ih (address + 1) length (by omega) next
      simpa only [Nat.succ_eq_add_one, Nat.add_comm offset 1, BitVec.ofNat_add, BitVec.add_assoc] using shifted

private theorem streamShift (w : Addr) : evalBitfield .W64 .UBFM w w 60 59 = w <<< (4 : Nat) := by
  have op : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp [evalBitfield, op]

private theorem streamRoom (w : Addr) :
    (w <<< (4 : Nat)) + 64 = BitVec.ofNat 64 (64 + 16 * w.toNat) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.mul_comm, BitVec.add_comm]
  rfl

private theorem tagNat (word : Addr) (n : Nat) (bound : n < 2 ^ 64) :
    word.toNat = n ↔ word = BitVec.ofNat 64 n := by
  constructor
  · intro tag
    exact (BitVec.ofNat_toNat 64 word).symm.trans (congrArg (BitVec.ofNat 64) tag)
  · intro tag
    rw [tag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

set_option linter.unusedSimpArgs false in
private theorem result_cases (s : State) : result s =
    if kind s = 1 then size s
    else if kind s = 7 then (s.mem.read64 (s.readReg64 .x0 + 24) <<< (4 : Nat)) + 64
    else if kind s = 2 then 0
    else if kind s = 3 ∨ kind s = 4 ∨ kind s = 5 then 16384
    else 1024 := by
  unfold result bytesNeeded
  split
  case h_1 =>
    rename_i h
    have tag : kind s = 1 := (tagNat _ 1 (by decide)).mp h
    simp [tag, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  case h_2 =>
    rename_i h
    have tag : kind s = 2 := (tagNat _ 2 (by decide)).mp h
    simp [tag]
  case h_3 =>
    rename_i h
    have tag : kind s = 3 := (tagNat _ 3 (by decide)).mp h
    simp [tag]
  case h_4 =>
    rename_i h
    have tag : kind s = 4 := (tagNat _ 4 (by decide)).mp h
    simp [tag]
  case h_5 =>
    rename_i h
    have tag : kind s = 5 := (tagNat _ 5 (by decide)).mp h
    simp [tag]
  case h_6 =>
    rename_i h
    have tag : kind s = 7 := (tagNat _ 7 (by decide)).mp h
    simpa [tag, count] using (streamRoom (s.mem.read64 (s.readReg64 .x0 + 24))).symm
  case h_7 =>
    rename_i _ h1 h2 h3 h4 h5 h7
    have h1' : kind s ≠ 1 := fun eq => h1 ((tagNat _ 1 (by decide)).mpr eq)
    have h2' : kind s ≠ 2 := fun eq => h2 ((tagNat _ 2 (by decide)).mpr eq)
    have h3' : kind s ≠ 3 := fun eq => h3 ((tagNat _ 3 (by decide)).mpr eq)
    have h4' : kind s ≠ 4 := fun eq => h4 ((tagNat _ 4 (by decide)).mpr eq)
    have h5' : kind s ≠ 5 := fun eq => h5 ((tagNat _ 5 (by decide)).mpr eq)
    have h7' : kind s ≠ 7 := fun eq => h7 ((tagNat _ 7 (by decide)).mpr eq)
    simp only [h1', h7', h2', h3', h4', h5', false_or, if_false]
    rfl

private theorem addWord (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

private theorem compareAt (base : Addr) (s : State) (imm : BitVec 12) (value : Addr)
    (known : s.readReg64 x9 = value) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr x9 imm false) s =
      (s.setPState (compareFlags value (imm.zeroExtend 64))).advancePC := by
  change (s.setPState (compareFlags (s.readReg64 x9) (imm.zeroExtend 64))).advancePC = _
  rw [known]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
private theorem executeSend (base : Addr) (s : State) (entry : Entry base s)
    (tag : kind s = 1) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨available, valid, _⟩ := entry.valid
  have readKind := canReadDrop _ _ 8 8 _ valid.headerFits entry.inputReadable
  have readSize : s.mem.canRead (s.readReg64 .x0) 8 = true := by
    simpa using canReadDrop _ _ 0 8 _ (show 0 + 8 ≤ (size s).toNat by have := valid.headerFits; omega) entry.inputReadable
  let t0 := s
  let t1 := (t0.writeReg64 x9 (kind s)).advancePC
  let t2 := (t1.setPState (compareFlags (kind s) 1)).advancePC
  let t3 := t2.advancePC
  let t4 := (t3.writeReg64 .x0 (size s)).advancePC
  let t5 := t4.setPC (t4.pc + 80)
  let t6 := (t5.setMem (referenceMemory s)).advancePC
  let t7 := (t6.writeReg64 .x0 0).advancePC
  let t8 := t7.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] t0 = t1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 8#64) 8 then _ else (t0.writeReg64 x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC) = _
    simp only [BitVec.add_zero, readKind, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e1 : (program base).evalInst instructions[1] t1 = t2 := by
    have tagRead : t1.readReg64 x9 = kind s := rfl
    exact compareAt base t1 1 (kind s) tagRead
  have e2 : (program base).evalInst instructions[2] t2 = t3 := by
    change (if !t2.pstate.z then t2.setPC (t2.pc + 12#64) else t2.advancePC) = _
    rw [show t2.pstate.z = (compareFlags (kind s) 1#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e3 : (program base).evalInst instructions[3] t3 = t4 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 0#64) 8 then _ else (t3.writeReg64 .x0 (s.mem.read64 (s.readReg64 .x0 + 0#64))).advancePC) = _
    simp only [BitVec.add_zero, readSize, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e4 : (program base).evalInst instructions[4] t4 = t5 := by
    rfl
  have e24 : (program base).evalInst instructions[24] t5 = t6 := by
    have value : result s = size s := by simp [result_cases, tag]
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _
      else (t5.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) (size s))).advancePC) = _
    simp only [BitVec.add_zero, entry.outputWritable, Bool.not_true, Bool.false_eq_true, if_false]
    unfold t6 referenceMemory
    rw [value]
  have e25 : (program base).evalInst instructions[25] t6 = t7 := by
    rfl
  have e26 : (program base).evalInst instructions[26] t7 = t8 := by
    rfl
  have written := write_loaded (ptr := s.readReg64 .x1) (result s) entry.loaded (by
    intro i j k
    have apart := entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.symm)
  refine ⟨t8, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have pathEq : path (kind s) = [0, 1, 2, 3, 4, 24, 25, 26] := by simp [path, tag]
    rw [callTrace, pathEq]
    have pc0 : t0.pc = base + BitVec.ofNat 64 (4 * 0) := by
      simpa using entry.pc
    refine atSite (s := t0) 0 entry.loaded entry.running pc0 readKind ?_ e0 ?_
    · change ( t0.pc, _) = _
      rw [pc0]
      rfl
    have pc1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      change t0.pc + 4#64 = _
      rw [pc0, BitVec.add_assoc]
      rfl
    refine atSite (s := t1) 1 entry.loaded entry.running pc1 (by trivial) ?_ e1 ?_
    · change ( t1.pc, _) = _
      rw [pc1]
      rfl
    have pc2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      change t1.pc + 4#64 = _
      rw [pc1, BitVec.add_assoc]
      rfl
    refine atSite (s := t2) 2 entry.loaded entry.running pc2 (by trivial) ?_ e2 ?_
    · change ( t2.pc, _) = _
      rw [pc2]
      rfl
    have pc3 : t3.pc = base + BitVec.ofNat 64 (4 * 3) := by
      change t2.pc + 4#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    refine atSite (s := t3) 3 entry.loaded entry.running pc3 (by change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true; rwa [BitVec.add_zero]) ?_ e3 ?_
    · change ( t3.pc, _) = _
      rw [pc3]
      change (_, some (s.readReg64 .x0 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc4 : t4.pc = base + BitVec.ofNat 64 (4 * 4) := by
      change t3.pc + 4#64 = _
      rw [pc3, BitVec.add_assoc]
      rfl
    refine atSite (s := t4) 4 entry.loaded entry.running pc4 (by trivial) ?_ e4 ?_
    · change ( t4.pc, _) = _
      rw [pc4]
      rfl
    have pc24 : t5.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change t4.pc + 80#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    refine atSite (s := t5) 24 entry.loaded entry.running pc24 (by change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.outputWritable) ?_ e24 ?_
    · change ( t5.pc, _) = _
      rw [pc24]
      change (_, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc25 : t6.pc = base + BitVec.ofNat 64 (4 * 25) := by
      change t5.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    refine atSite (s := t6) 25 written entry.running pc25 (by trivial) ?_ e25 ?_
    · change ( t6.pc, _) = _
      rw [pc25]
      rfl
    have pc26 : t7.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change t6.pc + 4#64 = _
      rw [pc25, BitVec.add_assoc]
      rfl
    refine atSite (s := t7) 26 written entry.running pc26 (by trivial) ?_ e26 ?_
    · change ( t7.pc, _) = _
      rw [pc26]
      rfl
    exact .done t8
  · intro i untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    simp [t8, t7, t6, t5, t4, t3, t2, t1, t0, State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, untouched.1, untouched.2.1, untouched.2.2, Ne.symm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
private theorem executeStream (base : Addr) (s : State) (entry : Entry base s)
    (tag : kind s = 7) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨available, valid, _⟩ := entry.valid
  have readKind := canReadDrop _ _ 8 8 _ valid.headerFits entry.inputReadable
  have layout : Valid available 7 (size s).toNat (count s).toNat := by simpa [tag] using valid
  have readCount := canReadDrop _ _ 24 8 _ (show 24 + 8 ≤ (size s).toNat by have := layout.streamPayloadFits; omega) entry.inputReadable
  let t0 := s
  let t1 := (t0.writeReg64 x9 (kind s)).advancePC
  let t2 := (t1.setPState (compareFlags (kind s) 1)).advancePC
  let t3 := t2.setPC (t2.pc + 12)
  let t4 := (t3.setPState (compareFlags (kind s) 7)).advancePC
  let t5 := t4.advancePC
  let t6 := (t5.writeReg64 x2 (s.mem.read64 (s.readReg64 .x0 + 24))).advancePC
  let t7 := (t6.writeReg64 x2 (s.mem.read64 (s.readReg64 .x0 + 24) <<< (4 : Nat))).advancePC
  let t8 := (t7.writeReg64 .x0 ((s.mem.read64 (s.readReg64 .x0 + 24) <<< (4 : Nat)) + 64)).advancePC
  let t9 := t8.setPC (t8.pc + 56)
  let t10 := (t9.setMem (referenceMemory s)).advancePC
  let t11 := (t10.writeReg64 .x0 0).advancePC
  let t12 := t11.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] t0 = t1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 8#64) 8 then _ else (t0.writeReg64 x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC) = _
    simp only [BitVec.add_zero, readKind, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e1 : (program base).evalInst instructions[1] t1 = t2 := by
    have tagRead : t1.readReg64 x9 = kind s := rfl
    exact compareAt base t1 1 (kind s) tagRead
  have e2 : (program base).evalInst instructions[2] t2 = t3 := by
    change (if !t2.pstate.z then t2.setPC (t2.pc + 12#64) else t2.advancePC) = _
    rw [show t2.pstate.z = (compareFlags (kind s) 1#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e5 : (program base).evalInst instructions[5] t3 = t4 := by
    have tagRead : t3.readReg64 x9 = kind s := rfl
    exact compareAt base t3 7 (kind s) tagRead
  have e6 : (program base).evalInst instructions[6] t4 = t5 := by
    change (if !t4.pstate.z then t4.setPC (t4.pc + 20#64) else t4.advancePC) = _
    rw [show t4.pstate.z = (compareFlags (kind s) 7#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e7 : (program base).evalInst instructions[7] t5 = t6 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 24#64) 8 then _ else (t5.writeReg64 x2 (s.mem.read64 (s.readReg64 .x0 + 24#64))).advancePC) = _
    simp only [BitVec.add_zero, readCount, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e8 : (program base).evalInst instructions[8] t6 = t7 := by
    change (t6.writeReg64 x2 (evalBitfield .W64 .UBFM (s.mem.read64 (s.readReg64 .x0 + 24)) (s.mem.read64 (s.readReg64 .x0 + 24)) 60 59)).advancePC = _
    rw [streamShift]
  have e9 : (program base).evalInst instructions[9] t7 = t8 := by
    change (t7.writeReg64 .x0 (AddWithCarry64 (s.mem.read64 (s.readReg64 .x0 + 24) <<< (4 : Nat)) 64 false).1).advancePC = _
    rw [addWord]
  have e10 : (program base).evalInst instructions[10] t8 = t9 := by
    rfl
  have e24 : (program base).evalInst instructions[24] t9 = t10 := by
    have value : result s = (s.mem.read64 (s.readReg64 .x0 + 24) <<< (4 : Nat)) + 64 := by simp [result_cases, tag]
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _
      else (t9.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) ((s.mem.read64 (s.readReg64 .x0 + 24) <<< (4 : Nat)) + 64))).advancePC) = _
    simp only [BitVec.add_zero, entry.outputWritable, Bool.not_true, Bool.false_eq_true, if_false]
    unfold t10 referenceMemory
    rw [value]
  have e25 : (program base).evalInst instructions[25] t10 = t11 := by
    rfl
  have e26 : (program base).evalInst instructions[26] t11 = t12 := by
    rfl
  have written := write_loaded (ptr := s.readReg64 .x1) (result s) entry.loaded (by
    intro i j k
    have apart := entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.symm)
  refine ⟨t12, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have pathEq : path (kind s) = [0, 1, 2, 5, 6, 7, 8, 9, 10, 24, 25, 26] := by simp [path, tag]
    rw [callTrace, pathEq]
    have pc0 : t0.pc = base + BitVec.ofNat 64 (4 * 0) := by
      simpa using entry.pc
    refine atSite (s := t0) 0 entry.loaded entry.running pc0 readKind ?_ e0 ?_
    · change ( t0.pc, _) = _
      rw [pc0]
      rfl
    have pc1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      change t0.pc + 4#64 = _
      rw [pc0, BitVec.add_assoc]
      rfl
    refine atSite (s := t1) 1 entry.loaded entry.running pc1 (by trivial) ?_ e1 ?_
    · change ( t1.pc, _) = _
      rw [pc1]
      rfl
    have pc2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      change t1.pc + 4#64 = _
      rw [pc1, BitVec.add_assoc]
      rfl
    refine atSite (s := t2) 2 entry.loaded entry.running pc2 (by trivial) ?_ e2 ?_
    · change ( t2.pc, _) = _
      rw [pc2]
      rfl
    have pc5 : t3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      change t2.pc + 12#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    refine atSite (s := t3) 5 entry.loaded entry.running pc5 (by trivial) ?_ e5 ?_
    · change ( t3.pc, _) = _
      rw [pc5]
      rfl
    have pc6 : t4.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change t3.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    refine atSite (s := t4) 6 entry.loaded entry.running pc6 (by trivial) ?_ e6 ?_
    · change ( t4.pc, _) = _
      rw [pc6]
      rfl
    have pc7 : t5.pc = base + BitVec.ofNat 64 (4 * 7) := by
      change t4.pc + 4#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    refine atSite (s := t5) 7 entry.loaded entry.running pc7 readCount ?_ e7 ?_
    · change ( t5.pc, _) = _
      rw [pc7]
      rfl
    have pc8 : t6.pc = base + BitVec.ofNat 64 (4 * 8) := by
      change t5.pc + 4#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    refine atSite (s := t6) 8 entry.loaded entry.running pc8 (by trivial) ?_ e8 ?_
    · change ( t6.pc, _) = _
      rw [pc8]
      rfl
    have pc9 : t7.pc = base + BitVec.ofNat 64 (4 * 9) := by
      change t6.pc + 4#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    refine atSite (s := t7) 9 entry.loaded entry.running pc9 (by trivial) ?_ e9 ?_
    · change ( t7.pc, _) = _
      rw [pc9]
      rfl
    have pc10 : t8.pc = base + BitVec.ofNat 64 (4 * 10) := by
      change t7.pc + 4#64 = _
      rw [pc9, BitVec.add_assoc]
      rfl
    refine atSite (s := t8) 10 entry.loaded entry.running pc10 (by trivial) ?_ e10 ?_
    · change ( t8.pc, _) = _
      rw [pc10]
      rfl
    have pc24 : t9.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change t8.pc + 56#64 = _
      rw [pc10, BitVec.add_assoc]
      rfl
    refine atSite (s := t9) 24 entry.loaded entry.running pc24 (by change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.outputWritable) ?_ e24 ?_
    · change ( t9.pc, _) = _
      rw [pc24]
      change (_, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc25 : t10.pc = base + BitVec.ofNat 64 (4 * 25) := by
      change t9.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    refine atSite (s := t10) 25 written entry.running pc25 (by trivial) ?_ e25 ?_
    · change ( t10.pc, _) = _
      rw [pc25]
      rfl
    have pc26 : t11.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change t10.pc + 4#64 = _
      rw [pc25, BitVec.add_assoc]
      rfl
    refine atSite (s := t11) 26 written entry.running pc26 (by trivial) ?_ e26 ?_
    · change ( t11.pc, _) = _
      rw [pc26]
      rfl
    exact .done t12
  · intro i untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, untouched.1, untouched.2.1, untouched.2.2, Ne.symm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
private theorem executeWakeup (base : Addr) (s : State) (entry : Entry base s)
    (tag : kind s = 2) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨available, valid, _⟩ := entry.valid
  have readKind := canReadDrop _ _ 8 8 _ valid.headerFits entry.inputReadable
  let t0 := s
  let t1 := (t0.writeReg64 x9 (kind s)).advancePC
  let t2 := (t1.setPState (compareFlags (kind s) 1)).advancePC
  let t3 := t2.setPC (t2.pc + 12)
  let t4 := (t3.setPState (compareFlags (kind s) 7)).advancePC
  let t5 := t4.setPC (t4.pc + 20)
  let t6 := (t5.setPState (compareFlags (kind s) 2)).advancePC
  let t7 := t6.advancePC
  let t8 := (t7.writeReg64 .x0 0).advancePC
  let t9 := t8.setPC (t8.pc + 40)
  let t10 := (t9.setMem (referenceMemory s)).advancePC
  let t11 := (t10.writeReg64 .x0 0).advancePC
  let t12 := t11.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] t0 = t1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 8#64) 8 then _ else (t0.writeReg64 x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC) = _
    simp only [BitVec.add_zero, readKind, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e1 : (program base).evalInst instructions[1] t1 = t2 := by
    have tagRead : t1.readReg64 x9 = kind s := rfl
    exact compareAt base t1 1 (kind s) tagRead
  have e2 : (program base).evalInst instructions[2] t2 = t3 := by
    change (if !t2.pstate.z then t2.setPC (t2.pc + 12#64) else t2.advancePC) = _
    rw [show t2.pstate.z = (compareFlags (kind s) 1#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e5 : (program base).evalInst instructions[5] t3 = t4 := by
    have tagRead : t3.readReg64 x9 = kind s := rfl
    exact compareAt base t3 7 (kind s) tagRead
  have e6 : (program base).evalInst instructions[6] t4 = t5 := by
    change (if !t4.pstate.z then t4.setPC (t4.pc + 20#64) else t4.advancePC) = _
    rw [show t4.pstate.z = (compareFlags (kind s) 7#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e11 : (program base).evalInst instructions[11] t5 = t6 := by
    have tagRead : t5.readReg64 x9 = kind s := rfl
    exact compareAt base t5 2 (kind s) tagRead
  have e12 : (program base).evalInst instructions[12] t6 = t7 := by
    change (if !t6.pstate.z then t6.setPC (t6.pc + 12#64) else t6.advancePC) = _
    rw [show t6.pstate.z = (compareFlags (kind s) 2#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e13 : (program base).evalInst instructions[13] t7 = t8 := by
    rfl
  have e14 : (program base).evalInst instructions[14] t8 = t9 := by
    rfl
  have e24 : (program base).evalInst instructions[24] t9 = t10 := by
    have value : result s = 0 := by simp [result_cases, tag]
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _
      else (t9.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) (0))).advancePC) = _
    simp only [BitVec.add_zero, entry.outputWritable, Bool.not_true, Bool.false_eq_true, if_false]
    unfold t10 referenceMemory
    rw [value]
  have e25 : (program base).evalInst instructions[25] t10 = t11 := by
    rfl
  have e26 : (program base).evalInst instructions[26] t11 = t12 := by
    rfl
  have written := write_loaded (ptr := s.readReg64 .x1) (result s) entry.loaded (by
    intro i j k
    have apart := entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.symm)
  refine ⟨t12, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have pathEq : path (kind s) = [0, 1, 2, 5, 6, 11, 12, 13, 14, 24, 25, 26] := by simp [path, tag]
    rw [callTrace, pathEq]
    have pc0 : t0.pc = base + BitVec.ofNat 64 (4 * 0) := by
      simpa using entry.pc
    refine atSite (s := t0) 0 entry.loaded entry.running pc0 readKind ?_ e0 ?_
    · change ( t0.pc, _) = _
      rw [pc0]
      rfl
    have pc1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      change t0.pc + 4#64 = _
      rw [pc0, BitVec.add_assoc]
      rfl
    refine atSite (s := t1) 1 entry.loaded entry.running pc1 (by trivial) ?_ e1 ?_
    · change ( t1.pc, _) = _
      rw [pc1]
      rfl
    have pc2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      change t1.pc + 4#64 = _
      rw [pc1, BitVec.add_assoc]
      rfl
    refine atSite (s := t2) 2 entry.loaded entry.running pc2 (by trivial) ?_ e2 ?_
    · change ( t2.pc, _) = _
      rw [pc2]
      rfl
    have pc5 : t3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      change t2.pc + 12#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    refine atSite (s := t3) 5 entry.loaded entry.running pc5 (by trivial) ?_ e5 ?_
    · change ( t3.pc, _) = _
      rw [pc5]
      rfl
    have pc6 : t4.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change t3.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    refine atSite (s := t4) 6 entry.loaded entry.running pc6 (by trivial) ?_ e6 ?_
    · change ( t4.pc, _) = _
      rw [pc6]
      rfl
    have pc11 : t5.pc = base + BitVec.ofNat 64 (4 * 11) := by
      change t4.pc + 20#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    refine atSite (s := t5) 11 entry.loaded entry.running pc11 (by trivial) ?_ e11 ?_
    · change ( t5.pc, _) = _
      rw [pc11]
      rfl
    have pc12 : t6.pc = base + BitVec.ofNat 64 (4 * 12) := by
      change t5.pc + 4#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    refine atSite (s := t6) 12 entry.loaded entry.running pc12 (by trivial) ?_ e12 ?_
    · change ( t6.pc, _) = _
      rw [pc12]
      rfl
    have pc13 : t7.pc = base + BitVec.ofNat 64 (4 * 13) := by
      change t6.pc + 4#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    refine atSite (s := t7) 13 entry.loaded entry.running pc13 (by trivial) ?_ e13 ?_
    · change ( t7.pc, _) = _
      rw [pc13]
      rfl
    have pc14 : t8.pc = base + BitVec.ofNat 64 (4 * 14) := by
      change t7.pc + 4#64 = _
      rw [pc13, BitVec.add_assoc]
      rfl
    refine atSite (s := t8) 14 entry.loaded entry.running pc14 (by trivial) ?_ e14 ?_
    · change ( t8.pc, _) = _
      rw [pc14]
      rfl
    have pc24 : t9.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change t8.pc + 40#64 = _
      rw [pc14, BitVec.add_assoc]
      rfl
    refine atSite (s := t9) 24 entry.loaded entry.running pc24 (by change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.outputWritable) ?_ e24 ?_
    · change ( t9.pc, _) = _
      rw [pc24]
      change (_, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc25 : t10.pc = base + BitVec.ofNat 64 (4 * 25) := by
      change t9.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    refine atSite (s := t10) 25 written entry.running pc25 (by trivial) ?_ e25 ?_
    · change ( t10.pc, _) = _
      rw [pc25]
      rfl
    have pc26 : t11.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change t10.pc + 4#64 = _
      rw [pc25, BitVec.add_assoc]
      rfl
    refine atSite (s := t11) 26 written entry.running pc26 (by trivial) ?_ e26 ?_
    · change ( t11.pc, _) = _
      rw [pc26]
      rfl
    exact .done t12
  · intro i untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, untouched.1, untouched.2.1, untouched.2.2, Ne.symm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
private theorem executeConnected (base : Addr) (s : State) (entry : Entry base s)
    (tag : kind s = 3) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨available, valid, _⟩ := entry.valid
  have readKind := canReadDrop _ _ 8 8 _ valid.headerFits entry.inputReadable
  let t0 := s
  let t1 := (t0.writeReg64 x9 (kind s)).advancePC
  let t2 := (t1.setPState (compareFlags (kind s) 1)).advancePC
  let t3 := t2.setPC (t2.pc + 12)
  let t4 := (t3.setPState (compareFlags (kind s) 7)).advancePC
  let t5 := t4.setPC (t4.pc + 20)
  let t6 := (t5.setPState (compareFlags (kind s) 2)).advancePC
  let t7 := t6.setPC (t6.pc + 12)
  let t8 := (t7.setPState (compareFlags (kind s) 3)).advancePC
  let t9 := t8.setPC (t8.pc + 28)
  let t10 := (t9.writeReg64 .x0 16384).advancePC
  let t11 := (t10.setMem (referenceMemory s)).advancePC
  let t12 := (t11.writeReg64 .x0 0).advancePC
  let t13 := t12.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] t0 = t1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 8#64) 8 then _ else (t0.writeReg64 x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC) = _
    simp only [BitVec.add_zero, readKind, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e1 : (program base).evalInst instructions[1] t1 = t2 := by
    have tagRead : t1.readReg64 x9 = kind s := rfl
    exact compareAt base t1 1 (kind s) tagRead
  have e2 : (program base).evalInst instructions[2] t2 = t3 := by
    change (if !t2.pstate.z then t2.setPC (t2.pc + 12#64) else t2.advancePC) = _
    rw [show t2.pstate.z = (compareFlags (kind s) 1#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e5 : (program base).evalInst instructions[5] t3 = t4 := by
    have tagRead : t3.readReg64 x9 = kind s := rfl
    exact compareAt base t3 7 (kind s) tagRead
  have e6 : (program base).evalInst instructions[6] t4 = t5 := by
    change (if !t4.pstate.z then t4.setPC (t4.pc + 20#64) else t4.advancePC) = _
    rw [show t4.pstate.z = (compareFlags (kind s) 7#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e11 : (program base).evalInst instructions[11] t5 = t6 := by
    have tagRead : t5.readReg64 x9 = kind s := rfl
    exact compareAt base t5 2 (kind s) tagRead
  have e12 : (program base).evalInst instructions[12] t6 = t7 := by
    change (if !t6.pstate.z then t6.setPC (t6.pc + 12#64) else t6.advancePC) = _
    rw [show t6.pstate.z = (compareFlags (kind s) 2#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e15 : (program base).evalInst instructions[15] t7 = t8 := by
    have tagRead : t7.readReg64 x9 = kind s := rfl
    exact compareAt base t7 3 (kind s) tagRead
  have e16 : (program base).evalInst instructions[16] t8 = t9 := by
    change (if t8.pstate.z then t8.setPC (t8.pc + 28#64) else t8.advancePC) = _
    rw [show t8.pstate.z = (compareFlags (kind s) 3#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e23 : (program base).evalInst instructions[23] t9 = t10 := by
    rfl
  have e24 : (program base).evalInst instructions[24] t10 = t11 := by
    have value : result s = 16384 := by simp [result_cases, tag]
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _
      else (t10.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) (16384))).advancePC) = _
    simp only [BitVec.add_zero, entry.outputWritable, Bool.not_true, Bool.false_eq_true, if_false]
    unfold t11 referenceMemory
    rw [value]
  have e25 : (program base).evalInst instructions[25] t11 = t12 := by
    rfl
  have e26 : (program base).evalInst instructions[26] t12 = t13 := by
    rfl
  have written := write_loaded (ptr := s.readReg64 .x1) (result s) entry.loaded (by
    intro i j k
    have apart := entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.symm)
  refine ⟨t13, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have pathEq : path (kind s) = [0, 1, 2, 5, 6, 11, 12, 15, 16, 23, 24, 25, 26] := by simp [path, tag]
    rw [callTrace, pathEq]
    have pc0 : t0.pc = base + BitVec.ofNat 64 (4 * 0) := by
      simpa using entry.pc
    refine atSite (s := t0) 0 entry.loaded entry.running pc0 readKind ?_ e0 ?_
    · change ( t0.pc, _) = _
      rw [pc0]
      rfl
    have pc1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      change t0.pc + 4#64 = _
      rw [pc0, BitVec.add_assoc]
      rfl
    refine atSite (s := t1) 1 entry.loaded entry.running pc1 (by trivial) ?_ e1 ?_
    · change ( t1.pc, _) = _
      rw [pc1]
      rfl
    have pc2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      change t1.pc + 4#64 = _
      rw [pc1, BitVec.add_assoc]
      rfl
    refine atSite (s := t2) 2 entry.loaded entry.running pc2 (by trivial) ?_ e2 ?_
    · change ( t2.pc, _) = _
      rw [pc2]
      rfl
    have pc5 : t3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      change t2.pc + 12#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    refine atSite (s := t3) 5 entry.loaded entry.running pc5 (by trivial) ?_ e5 ?_
    · change ( t3.pc, _) = _
      rw [pc5]
      rfl
    have pc6 : t4.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change t3.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    refine atSite (s := t4) 6 entry.loaded entry.running pc6 (by trivial) ?_ e6 ?_
    · change ( t4.pc, _) = _
      rw [pc6]
      rfl
    have pc11 : t5.pc = base + BitVec.ofNat 64 (4 * 11) := by
      change t4.pc + 20#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    refine atSite (s := t5) 11 entry.loaded entry.running pc11 (by trivial) ?_ e11 ?_
    · change ( t5.pc, _) = _
      rw [pc11]
      rfl
    have pc12 : t6.pc = base + BitVec.ofNat 64 (4 * 12) := by
      change t5.pc + 4#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    refine atSite (s := t6) 12 entry.loaded entry.running pc12 (by trivial) ?_ e12 ?_
    · change ( t6.pc, _) = _
      rw [pc12]
      rfl
    have pc15 : t7.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change t6.pc + 12#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    refine atSite (s := t7) 15 entry.loaded entry.running pc15 (by trivial) ?_ e15 ?_
    · change ( t7.pc, _) = _
      rw [pc15]
      rfl
    have pc16 : t8.pc = base + BitVec.ofNat 64 (4 * 16) := by
      change t7.pc + 4#64 = _
      rw [pc15, BitVec.add_assoc]
      rfl
    refine atSite (s := t8) 16 entry.loaded entry.running pc16 (by trivial) ?_ e16 ?_
    · change ( t8.pc, _) = _
      rw [pc16]
      rfl
    have pc23 : t9.pc = base + BitVec.ofNat 64 (4 * 23) := by
      change t8.pc + 28#64 = _
      rw [pc16, BitVec.add_assoc]
      rfl
    refine atSite (s := t9) 23 entry.loaded entry.running pc23 (by trivial) ?_ e23 ?_
    · change ( t9.pc, _) = _
      rw [pc23]
      rfl
    have pc24 : t10.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change t9.pc + 4#64 = _
      rw [pc23, BitVec.add_assoc]
      rfl
    refine atSite (s := t10) 24 entry.loaded entry.running pc24 (by change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.outputWritable) ?_ e24 ?_
    · change ( t10.pc, _) = _
      rw [pc24]
      change (_, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc25 : t11.pc = base + BitVec.ofNat 64 (4 * 25) := by
      change t10.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    refine atSite (s := t11) 25 written entry.running pc25 (by trivial) ?_ e25 ?_
    · change ( t11.pc, _) = _
      rw [pc25]
      rfl
    have pc26 : t12.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change t11.pc + 4#64 = _
      rw [pc25, BitVec.add_assoc]
      rfl
    refine atSite (s := t12) 26 written entry.running pc26 (by trivial) ?_ e26 ?_
    · change ( t12.pc, _) = _
      rw [pc26]
      rfl
    exact .done t13
  · intro i untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    simp [t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, untouched.1, untouched.2.1, untouched.2.2, Ne.symm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
private theorem executeDialFailed (base : Addr) (s : State) (entry : Entry base s)
    (tag : kind s = 4) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨available, valid, _⟩ := entry.valid
  have readKind := canReadDrop _ _ 8 8 _ valid.headerFits entry.inputReadable
  let t0 := s
  let t1 := (t0.writeReg64 x9 (kind s)).advancePC
  let t2 := (t1.setPState (compareFlags (kind s) 1)).advancePC
  let t3 := t2.setPC (t2.pc + 12)
  let t4 := (t3.setPState (compareFlags (kind s) 7)).advancePC
  let t5 := t4.setPC (t4.pc + 20)
  let t6 := (t5.setPState (compareFlags (kind s) 2)).advancePC
  let t7 := t6.setPC (t6.pc + 12)
  let t8 := (t7.setPState (compareFlags (kind s) 3)).advancePC
  let t9 := t8.advancePC
  let t10 := (t9.setPState (compareFlags (kind s) 4)).advancePC
  let t11 := t10.setPC (t10.pc + 20)
  let t12 := (t11.writeReg64 .x0 16384).advancePC
  let t13 := (t12.setMem (referenceMemory s)).advancePC
  let t14 := (t13.writeReg64 .x0 0).advancePC
  let t15 := t14.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] t0 = t1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 8#64) 8 then _ else (t0.writeReg64 x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC) = _
    simp only [BitVec.add_zero, readKind, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e1 : (program base).evalInst instructions[1] t1 = t2 := by
    have tagRead : t1.readReg64 x9 = kind s := rfl
    exact compareAt base t1 1 (kind s) tagRead
  have e2 : (program base).evalInst instructions[2] t2 = t3 := by
    change (if !t2.pstate.z then t2.setPC (t2.pc + 12#64) else t2.advancePC) = _
    rw [show t2.pstate.z = (compareFlags (kind s) 1#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e5 : (program base).evalInst instructions[5] t3 = t4 := by
    have tagRead : t3.readReg64 x9 = kind s := rfl
    exact compareAt base t3 7 (kind s) tagRead
  have e6 : (program base).evalInst instructions[6] t4 = t5 := by
    change (if !t4.pstate.z then t4.setPC (t4.pc + 20#64) else t4.advancePC) = _
    rw [show t4.pstate.z = (compareFlags (kind s) 7#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e11 : (program base).evalInst instructions[11] t5 = t6 := by
    have tagRead : t5.readReg64 x9 = kind s := rfl
    exact compareAt base t5 2 (kind s) tagRead
  have e12 : (program base).evalInst instructions[12] t6 = t7 := by
    change (if !t6.pstate.z then t6.setPC (t6.pc + 12#64) else t6.advancePC) = _
    rw [show t6.pstate.z = (compareFlags (kind s) 2#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e15 : (program base).evalInst instructions[15] t7 = t8 := by
    have tagRead : t7.readReg64 x9 = kind s := rfl
    exact compareAt base t7 3 (kind s) tagRead
  have e16 : (program base).evalInst instructions[16] t8 = t9 := by
    change (if t8.pstate.z then t8.setPC (t8.pc + 28#64) else t8.advancePC) = _
    rw [show t8.pstate.z = (compareFlags (kind s) 3#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e17 : (program base).evalInst instructions[17] t9 = t10 := by
    have tagRead : t9.readReg64 x9 = kind s := rfl
    exact compareAt base t9 4 (kind s) tagRead
  have e18 : (program base).evalInst instructions[18] t10 = t11 := by
    change (if t10.pstate.z then t10.setPC (t10.pc + 20#64) else t10.advancePC) = _
    rw [show t10.pstate.z = (compareFlags (kind s) 4#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e23 : (program base).evalInst instructions[23] t11 = t12 := by
    rfl
  have e24 : (program base).evalInst instructions[24] t12 = t13 := by
    have value : result s = 16384 := by simp [result_cases, tag]
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _
      else (t12.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) (16384))).advancePC) = _
    simp only [BitVec.add_zero, entry.outputWritable, Bool.not_true, Bool.false_eq_true, if_false]
    unfold t13 referenceMemory
    rw [value]
  have e25 : (program base).evalInst instructions[25] t13 = t14 := by
    rfl
  have e26 : (program base).evalInst instructions[26] t14 = t15 := by
    rfl
  have written := write_loaded (ptr := s.readReg64 .x1) (result s) entry.loaded (by
    intro i j k
    have apart := entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.symm)
  refine ⟨t15, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have pathEq : path (kind s) = [0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 23, 24, 25, 26] := by simp [path, tag]
    rw [callTrace, pathEq]
    have pc0 : t0.pc = base + BitVec.ofNat 64 (4 * 0) := by
      simpa using entry.pc
    refine atSite (s := t0) 0 entry.loaded entry.running pc0 readKind ?_ e0 ?_
    · change ( t0.pc, _) = _
      rw [pc0]
      rfl
    have pc1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      change t0.pc + 4#64 = _
      rw [pc0, BitVec.add_assoc]
      rfl
    refine atSite (s := t1) 1 entry.loaded entry.running pc1 (by trivial) ?_ e1 ?_
    · change ( t1.pc, _) = _
      rw [pc1]
      rfl
    have pc2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      change t1.pc + 4#64 = _
      rw [pc1, BitVec.add_assoc]
      rfl
    refine atSite (s := t2) 2 entry.loaded entry.running pc2 (by trivial) ?_ e2 ?_
    · change ( t2.pc, _) = _
      rw [pc2]
      rfl
    have pc5 : t3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      change t2.pc + 12#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    refine atSite (s := t3) 5 entry.loaded entry.running pc5 (by trivial) ?_ e5 ?_
    · change ( t3.pc, _) = _
      rw [pc5]
      rfl
    have pc6 : t4.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change t3.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    refine atSite (s := t4) 6 entry.loaded entry.running pc6 (by trivial) ?_ e6 ?_
    · change ( t4.pc, _) = _
      rw [pc6]
      rfl
    have pc11 : t5.pc = base + BitVec.ofNat 64 (4 * 11) := by
      change t4.pc + 20#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    refine atSite (s := t5) 11 entry.loaded entry.running pc11 (by trivial) ?_ e11 ?_
    · change ( t5.pc, _) = _
      rw [pc11]
      rfl
    have pc12 : t6.pc = base + BitVec.ofNat 64 (4 * 12) := by
      change t5.pc + 4#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    refine atSite (s := t6) 12 entry.loaded entry.running pc12 (by trivial) ?_ e12 ?_
    · change ( t6.pc, _) = _
      rw [pc12]
      rfl
    have pc15 : t7.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change t6.pc + 12#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    refine atSite (s := t7) 15 entry.loaded entry.running pc15 (by trivial) ?_ e15 ?_
    · change ( t7.pc, _) = _
      rw [pc15]
      rfl
    have pc16 : t8.pc = base + BitVec.ofNat 64 (4 * 16) := by
      change t7.pc + 4#64 = _
      rw [pc15, BitVec.add_assoc]
      rfl
    refine atSite (s := t8) 16 entry.loaded entry.running pc16 (by trivial) ?_ e16 ?_
    · change ( t8.pc, _) = _
      rw [pc16]
      rfl
    have pc17 : t9.pc = base + BitVec.ofNat 64 (4 * 17) := by
      change t8.pc + 4#64 = _
      rw [pc16, BitVec.add_assoc]
      rfl
    refine atSite (s := t9) 17 entry.loaded entry.running pc17 (by trivial) ?_ e17 ?_
    · change ( t9.pc, _) = _
      rw [pc17]
      rfl
    have pc18 : t10.pc = base + BitVec.ofNat 64 (4 * 18) := by
      change t9.pc + 4#64 = _
      rw [pc17, BitVec.add_assoc]
      rfl
    refine atSite (s := t10) 18 entry.loaded entry.running pc18 (by trivial) ?_ e18 ?_
    · change ( t10.pc, _) = _
      rw [pc18]
      rfl
    have pc23 : t11.pc = base + BitVec.ofNat 64 (4 * 23) := by
      change t10.pc + 20#64 = _
      rw [pc18, BitVec.add_assoc]
      rfl
    refine atSite (s := t11) 23 entry.loaded entry.running pc23 (by trivial) ?_ e23 ?_
    · change ( t11.pc, _) = _
      rw [pc23]
      rfl
    have pc24 : t12.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change t11.pc + 4#64 = _
      rw [pc23, BitVec.add_assoc]
      rfl
    refine atSite (s := t12) 24 entry.loaded entry.running pc24 (by change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.outputWritable) ?_ e24 ?_
    · change ( t12.pc, _) = _
      rw [pc24]
      change (_, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc25 : t13.pc = base + BitVec.ofNat 64 (4 * 25) := by
      change t12.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    refine atSite (s := t13) 25 written entry.running pc25 (by trivial) ?_ e25 ?_
    · change ( t13.pc, _) = _
      rw [pc25]
      rfl
    have pc26 : t14.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change t13.pc + 4#64 = _
      rw [pc25, BitVec.add_assoc]
      rfl
    refine atSite (s := t14) 26 written entry.running pc26 (by trivial) ?_ e26 ?_
    · change ( t14.pc, _) = _
      rw [pc26]
      rfl
    exact .done t15
  · intro i untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    simp [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, untouched.1, untouched.2.1, untouched.2.2, Ne.symm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
private theorem executeClosed (base : Addr) (s : State) (entry : Entry base s)
    (tag : kind s = 5) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨available, valid, _⟩ := entry.valid
  have readKind := canReadDrop _ _ 8 8 _ valid.headerFits entry.inputReadable
  let t0 := s
  let t1 := (t0.writeReg64 x9 (kind s)).advancePC
  let t2 := (t1.setPState (compareFlags (kind s) 1)).advancePC
  let t3 := t2.setPC (t2.pc + 12)
  let t4 := (t3.setPState (compareFlags (kind s) 7)).advancePC
  let t5 := t4.setPC (t4.pc + 20)
  let t6 := (t5.setPState (compareFlags (kind s) 2)).advancePC
  let t7 := t6.setPC (t6.pc + 12)
  let t8 := (t7.setPState (compareFlags (kind s) 3)).advancePC
  let t9 := t8.advancePC
  let t10 := (t9.setPState (compareFlags (kind s) 4)).advancePC
  let t11 := t10.advancePC
  let t12 := (t11.setPState (compareFlags (kind s) 5)).advancePC
  let t13 := t12.setPC (t12.pc + 12)
  let t14 := (t13.writeReg64 .x0 16384).advancePC
  let t15 := (t14.setMem (referenceMemory s)).advancePC
  let t16 := (t15.writeReg64 .x0 0).advancePC
  let t17 := t16.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] t0 = t1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 8#64) 8 then _ else (t0.writeReg64 x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC) = _
    simp only [BitVec.add_zero, readKind, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e1 : (program base).evalInst instructions[1] t1 = t2 := by
    have tagRead : t1.readReg64 x9 = kind s := rfl
    exact compareAt base t1 1 (kind s) tagRead
  have e2 : (program base).evalInst instructions[2] t2 = t3 := by
    change (if !t2.pstate.z then t2.setPC (t2.pc + 12#64) else t2.advancePC) = _
    rw [show t2.pstate.z = (compareFlags (kind s) 1#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e5 : (program base).evalInst instructions[5] t3 = t4 := by
    have tagRead : t3.readReg64 x9 = kind s := rfl
    exact compareAt base t3 7 (kind s) tagRead
  have e6 : (program base).evalInst instructions[6] t4 = t5 := by
    change (if !t4.pstate.z then t4.setPC (t4.pc + 20#64) else t4.advancePC) = _
    rw [show t4.pstate.z = (compareFlags (kind s) 7#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e11 : (program base).evalInst instructions[11] t5 = t6 := by
    have tagRead : t5.readReg64 x9 = kind s := rfl
    exact compareAt base t5 2 (kind s) tagRead
  have e12 : (program base).evalInst instructions[12] t6 = t7 := by
    change (if !t6.pstate.z then t6.setPC (t6.pc + 12#64) else t6.advancePC) = _
    rw [show t6.pstate.z = (compareFlags (kind s) 2#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e15 : (program base).evalInst instructions[15] t7 = t8 := by
    have tagRead : t7.readReg64 x9 = kind s := rfl
    exact compareAt base t7 3 (kind s) tagRead
  have e16 : (program base).evalInst instructions[16] t8 = t9 := by
    change (if t8.pstate.z then t8.setPC (t8.pc + 28#64) else t8.advancePC) = _
    rw [show t8.pstate.z = (compareFlags (kind s) 3#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e17 : (program base).evalInst instructions[17] t9 = t10 := by
    have tagRead : t9.readReg64 x9 = kind s := rfl
    exact compareAt base t9 4 (kind s) tagRead
  have e18 : (program base).evalInst instructions[18] t10 = t11 := by
    change (if t10.pstate.z then t10.setPC (t10.pc + 20#64) else t10.advancePC) = _
    rw [show t10.pstate.z = (compareFlags (kind s) 4#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e19 : (program base).evalInst instructions[19] t11 = t12 := by
    have tagRead : t11.readReg64 x9 = kind s := rfl
    exact compareAt base t11 5 (kind s) tagRead
  have e20 : (program base).evalInst instructions[20] t12 = t13 := by
    change (if t12.pstate.z then t12.setPC (t12.pc + 12#64) else t12.advancePC) = _
    rw [show t12.pstate.z = (compareFlags (kind s) 5#64).z from rfl]
    rw [compare_z, tag]
    rfl
  have e23 : (program base).evalInst instructions[23] t13 = t14 := by
    rfl
  have e24 : (program base).evalInst instructions[24] t14 = t15 := by
    have value : result s = 16384 := by simp [result_cases, tag]
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _
      else (t14.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) (16384))).advancePC) = _
    simp only [BitVec.add_zero, entry.outputWritable, Bool.not_true, Bool.false_eq_true, if_false]
    unfold t15 referenceMemory
    rw [value]
  have e25 : (program base).evalInst instructions[25] t15 = t16 := by
    rfl
  have e26 : (program base).evalInst instructions[26] t16 = t17 := by
    rfl
  have written := write_loaded (ptr := s.readReg64 .x1) (result s) entry.loaded (by
    intro i j k
    have apart := entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.symm)
  refine ⟨t17, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have pathEq : path (kind s) = [0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26] := by simp [path, tag]
    rw [callTrace, pathEq]
    have pc0 : t0.pc = base + BitVec.ofNat 64 (4 * 0) := by
      simpa using entry.pc
    refine atSite (s := t0) 0 entry.loaded entry.running pc0 readKind ?_ e0 ?_
    · change ( t0.pc, _) = _
      rw [pc0]
      rfl
    have pc1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      change t0.pc + 4#64 = _
      rw [pc0, BitVec.add_assoc]
      rfl
    refine atSite (s := t1) 1 entry.loaded entry.running pc1 (by trivial) ?_ e1 ?_
    · change ( t1.pc, _) = _
      rw [pc1]
      rfl
    have pc2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      change t1.pc + 4#64 = _
      rw [pc1, BitVec.add_assoc]
      rfl
    refine atSite (s := t2) 2 entry.loaded entry.running pc2 (by trivial) ?_ e2 ?_
    · change ( t2.pc, _) = _
      rw [pc2]
      rfl
    have pc5 : t3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      change t2.pc + 12#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    refine atSite (s := t3) 5 entry.loaded entry.running pc5 (by trivial) ?_ e5 ?_
    · change ( t3.pc, _) = _
      rw [pc5]
      rfl
    have pc6 : t4.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change t3.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    refine atSite (s := t4) 6 entry.loaded entry.running pc6 (by trivial) ?_ e6 ?_
    · change ( t4.pc, _) = _
      rw [pc6]
      rfl
    have pc11 : t5.pc = base + BitVec.ofNat 64 (4 * 11) := by
      change t4.pc + 20#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    refine atSite (s := t5) 11 entry.loaded entry.running pc11 (by trivial) ?_ e11 ?_
    · change ( t5.pc, _) = _
      rw [pc11]
      rfl
    have pc12 : t6.pc = base + BitVec.ofNat 64 (4 * 12) := by
      change t5.pc + 4#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    refine atSite (s := t6) 12 entry.loaded entry.running pc12 (by trivial) ?_ e12 ?_
    · change ( t6.pc, _) = _
      rw [pc12]
      rfl
    have pc15 : t7.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change t6.pc + 12#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    refine atSite (s := t7) 15 entry.loaded entry.running pc15 (by trivial) ?_ e15 ?_
    · change ( t7.pc, _) = _
      rw [pc15]
      rfl
    have pc16 : t8.pc = base + BitVec.ofNat 64 (4 * 16) := by
      change t7.pc + 4#64 = _
      rw [pc15, BitVec.add_assoc]
      rfl
    refine atSite (s := t8) 16 entry.loaded entry.running pc16 (by trivial) ?_ e16 ?_
    · change ( t8.pc, _) = _
      rw [pc16]
      rfl
    have pc17 : t9.pc = base + BitVec.ofNat 64 (4 * 17) := by
      change t8.pc + 4#64 = _
      rw [pc16, BitVec.add_assoc]
      rfl
    refine atSite (s := t9) 17 entry.loaded entry.running pc17 (by trivial) ?_ e17 ?_
    · change ( t9.pc, _) = _
      rw [pc17]
      rfl
    have pc18 : t10.pc = base + BitVec.ofNat 64 (4 * 18) := by
      change t9.pc + 4#64 = _
      rw [pc17, BitVec.add_assoc]
      rfl
    refine atSite (s := t10) 18 entry.loaded entry.running pc18 (by trivial) ?_ e18 ?_
    · change ( t10.pc, _) = _
      rw [pc18]
      rfl
    have pc19 : t11.pc = base + BitVec.ofNat 64 (4 * 19) := by
      change t10.pc + 4#64 = _
      rw [pc18, BitVec.add_assoc]
      rfl
    refine atSite (s := t11) 19 entry.loaded entry.running pc19 (by trivial) ?_ e19 ?_
    · change ( t11.pc, _) = _
      rw [pc19]
      rfl
    have pc20 : t12.pc = base + BitVec.ofNat 64 (4 * 20) := by
      change t11.pc + 4#64 = _
      rw [pc19, BitVec.add_assoc]
      rfl
    refine atSite (s := t12) 20 entry.loaded entry.running pc20 (by trivial) ?_ e20 ?_
    · change ( t12.pc, _) = _
      rw [pc20]
      rfl
    have pc23 : t13.pc = base + BitVec.ofNat 64 (4 * 23) := by
      change t12.pc + 12#64 = _
      rw [pc20, BitVec.add_assoc]
      rfl
    refine atSite (s := t13) 23 entry.loaded entry.running pc23 (by trivial) ?_ e23 ?_
    · change ( t13.pc, _) = _
      rw [pc23]
      rfl
    have pc24 : t14.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change t13.pc + 4#64 = _
      rw [pc23, BitVec.add_assoc]
      rfl
    refine atSite (s := t14) 24 entry.loaded entry.running pc24 (by change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.outputWritable) ?_ e24 ?_
    · change ( t14.pc, _) = _
      rw [pc24]
      change (_, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc25 : t15.pc = base + BitVec.ofNat 64 (4 * 25) := by
      change t14.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    refine atSite (s := t15) 25 written entry.running pc25 (by trivial) ?_ e25 ?_
    · change ( t15.pc, _) = _
      rw [pc25]
      rfl
    have pc26 : t16.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change t15.pc + 4#64 = _
      rw [pc25, BitVec.add_assoc]
      rfl
    refine atSite (s := t16) 26 written entry.running pc26 (by trivial) ?_ e26 ?_
    · change ( t16.pc, _) = _
      rw [pc26]
      rfl
    exact .done t17
  · intro i untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    simp [t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, untouched.1, untouched.2.1, untouched.2.2, Ne.symm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
private theorem executeRemaining (base : Addr) (s : State) (entry : Entry base s)
    (not1 : kind s ≠ 1#64) (not2 : kind s ≠ 2#64) (not3 : kind s ≠ 3#64) (not4 : kind s ≠ 4#64) (not5 : kind s ≠ 5#64) (not7 : kind s ≠ 7#64) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨available, valid, _⟩ := entry.valid
  have readKind := canReadDrop _ _ 8 8 _ valid.headerFits entry.inputReadable
  let t0 := s
  let t1 := (t0.writeReg64 x9 (kind s)).advancePC
  let t2 := (t1.setPState (compareFlags (kind s) 1)).advancePC
  let t3 := t2.setPC (t2.pc + 12)
  let t4 := (t3.setPState (compareFlags (kind s) 7)).advancePC
  let t5 := t4.setPC (t4.pc + 20)
  let t6 := (t5.setPState (compareFlags (kind s) 2)).advancePC
  let t7 := t6.setPC (t6.pc + 12)
  let t8 := (t7.setPState (compareFlags (kind s) 3)).advancePC
  let t9 := t8.advancePC
  let t10 := (t9.setPState (compareFlags (kind s) 4)).advancePC
  let t11 := t10.advancePC
  let t12 := (t11.setPState (compareFlags (kind s) 5)).advancePC
  let t13 := t12.advancePC
  let t14 := (t13.writeReg64 .x0 1024).advancePC
  let t15 := t14.setPC (t14.pc + 8)
  let t16 := (t15.setMem (referenceMemory s)).advancePC
  let t17 := (t16.writeReg64 .x0 0).advancePC
  let t18 := t17.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] t0 = t1 := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 8#64) 8 then _ else (t0.writeReg64 x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC) = _
    simp only [BitVec.add_zero, readKind, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have e1 : (program base).evalInst instructions[1] t1 = t2 := by
    have tagRead : t1.readReg64 x9 = kind s := rfl
    exact compareAt base t1 1 (kind s) tagRead
  have e2 : (program base).evalInst instructions[2] t2 = t3 := by
    change (if !t2.pstate.z then t2.setPC (t2.pc + 12#64) else t2.advancePC) = _
    rw [show t2.pstate.z = (compareFlags (kind s) 1#64).z from rfl]
    rw [compare_z, beq_eq_false_iff_ne.mpr not1]
    rfl
  have e5 : (program base).evalInst instructions[5] t3 = t4 := by
    have tagRead : t3.readReg64 x9 = kind s := rfl
    exact compareAt base t3 7 (kind s) tagRead
  have e6 : (program base).evalInst instructions[6] t4 = t5 := by
    change (if !t4.pstate.z then t4.setPC (t4.pc + 20#64) else t4.advancePC) = _
    rw [show t4.pstate.z = (compareFlags (kind s) 7#64).z from rfl]
    rw [compare_z, beq_eq_false_iff_ne.mpr not7]
    rfl
  have e11 : (program base).evalInst instructions[11] t5 = t6 := by
    have tagRead : t5.readReg64 x9 = kind s := rfl
    exact compareAt base t5 2 (kind s) tagRead
  have e12 : (program base).evalInst instructions[12] t6 = t7 := by
    change (if !t6.pstate.z then t6.setPC (t6.pc + 12#64) else t6.advancePC) = _
    rw [show t6.pstate.z = (compareFlags (kind s) 2#64).z from rfl]
    rw [compare_z, beq_eq_false_iff_ne.mpr not2]
    rfl
  have e15 : (program base).evalInst instructions[15] t7 = t8 := by
    have tagRead : t7.readReg64 x9 = kind s := rfl
    exact compareAt base t7 3 (kind s) tagRead
  have e16 : (program base).evalInst instructions[16] t8 = t9 := by
    change (if t8.pstate.z then t8.setPC (t8.pc + 28#64) else t8.advancePC) = _
    rw [show t8.pstate.z = (compareFlags (kind s) 3#64).z from rfl]
    rw [compare_z, beq_eq_false_iff_ne.mpr not3]
    rfl
  have e17 : (program base).evalInst instructions[17] t9 = t10 := by
    have tagRead : t9.readReg64 x9 = kind s := rfl
    exact compareAt base t9 4 (kind s) tagRead
  have e18 : (program base).evalInst instructions[18] t10 = t11 := by
    change (if t10.pstate.z then t10.setPC (t10.pc + 20#64) else t10.advancePC) = _
    rw [show t10.pstate.z = (compareFlags (kind s) 4#64).z from rfl]
    rw [compare_z, beq_eq_false_iff_ne.mpr not4]
    rfl
  have e19 : (program base).evalInst instructions[19] t11 = t12 := by
    have tagRead : t11.readReg64 x9 = kind s := rfl
    exact compareAt base t11 5 (kind s) tagRead
  have e20 : (program base).evalInst instructions[20] t12 = t13 := by
    change (if t12.pstate.z then t12.setPC (t12.pc + 12#64) else t12.advancePC) = _
    rw [show t12.pstate.z = (compareFlags (kind s) 5#64).z from rfl]
    rw [compare_z, beq_eq_false_iff_ne.mpr not5]
    rfl
  have e21 : (program base).evalInst instructions[21] t13 = t14 := by
    rfl
  have e22 : (program base).evalInst instructions[22] t14 = t15 := by
    rfl
  have e24 : (program base).evalInst instructions[24] t15 = t16 := by
    have value : result s = 1024 := by simp [result_cases, not1, not2, not3, not4, not5, not7]
    change (if !s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 then _
      else (t15.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) (1024))).advancePC) = _
    simp only [BitVec.add_zero, entry.outputWritable, Bool.not_true, Bool.false_eq_true, if_false]
    unfold t16 referenceMemory
    rw [value]
  have e25 : (program base).evalInst instructions[25] t16 = t17 := by
    rfl
  have e26 : (program base).evalInst instructions[26] t17 = t18 := by
    rfl
  have written := write_loaded (ptr := s.readReg64 .x1) (result s) entry.loaded (by
    intro i j k
    have apart := entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.symm)
  refine ⟨t18, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have pathEq : path (kind s) = [0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26] := by simp [path, not1, not2, not3, not4, not5, not7]
    rw [callTrace, pathEq]
    have pc0 : t0.pc = base + BitVec.ofNat 64 (4 * 0) := by
      simpa using entry.pc
    refine atSite (s := t0) 0 entry.loaded entry.running pc0 readKind ?_ e0 ?_
    · change ( t0.pc, _) = _
      rw [pc0]
      rfl
    have pc1 : t1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      change t0.pc + 4#64 = _
      rw [pc0, BitVec.add_assoc]
      rfl
    refine atSite (s := t1) 1 entry.loaded entry.running pc1 (by trivial) ?_ e1 ?_
    · change ( t1.pc, _) = _
      rw [pc1]
      rfl
    have pc2 : t2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      change t1.pc + 4#64 = _
      rw [pc1, BitVec.add_assoc]
      rfl
    refine atSite (s := t2) 2 entry.loaded entry.running pc2 (by trivial) ?_ e2 ?_
    · change ( t2.pc, _) = _
      rw [pc2]
      rfl
    have pc5 : t3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      change t2.pc + 12#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    refine atSite (s := t3) 5 entry.loaded entry.running pc5 (by trivial) ?_ e5 ?_
    · change ( t3.pc, _) = _
      rw [pc5]
      rfl
    have pc6 : t4.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change t3.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    refine atSite (s := t4) 6 entry.loaded entry.running pc6 (by trivial) ?_ e6 ?_
    · change ( t4.pc, _) = _
      rw [pc6]
      rfl
    have pc11 : t5.pc = base + BitVec.ofNat 64 (4 * 11) := by
      change t4.pc + 20#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    refine atSite (s := t5) 11 entry.loaded entry.running pc11 (by trivial) ?_ e11 ?_
    · change ( t5.pc, _) = _
      rw [pc11]
      rfl
    have pc12 : t6.pc = base + BitVec.ofNat 64 (4 * 12) := by
      change t5.pc + 4#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    refine atSite (s := t6) 12 entry.loaded entry.running pc12 (by trivial) ?_ e12 ?_
    · change ( t6.pc, _) = _
      rw [pc12]
      rfl
    have pc15 : t7.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change t6.pc + 12#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    refine atSite (s := t7) 15 entry.loaded entry.running pc15 (by trivial) ?_ e15 ?_
    · change ( t7.pc, _) = _
      rw [pc15]
      rfl
    have pc16 : t8.pc = base + BitVec.ofNat 64 (4 * 16) := by
      change t7.pc + 4#64 = _
      rw [pc15, BitVec.add_assoc]
      rfl
    refine atSite (s := t8) 16 entry.loaded entry.running pc16 (by trivial) ?_ e16 ?_
    · change ( t8.pc, _) = _
      rw [pc16]
      rfl
    have pc17 : t9.pc = base + BitVec.ofNat 64 (4 * 17) := by
      change t8.pc + 4#64 = _
      rw [pc16, BitVec.add_assoc]
      rfl
    refine atSite (s := t9) 17 entry.loaded entry.running pc17 (by trivial) ?_ e17 ?_
    · change ( t9.pc, _) = _
      rw [pc17]
      rfl
    have pc18 : t10.pc = base + BitVec.ofNat 64 (4 * 18) := by
      change t9.pc + 4#64 = _
      rw [pc17, BitVec.add_assoc]
      rfl
    refine atSite (s := t10) 18 entry.loaded entry.running pc18 (by trivial) ?_ e18 ?_
    · change ( t10.pc, _) = _
      rw [pc18]
      rfl
    have pc19 : t11.pc = base + BitVec.ofNat 64 (4 * 19) := by
      change t10.pc + 4#64 = _
      rw [pc18, BitVec.add_assoc]
      rfl
    refine atSite (s := t11) 19 entry.loaded entry.running pc19 (by trivial) ?_ e19 ?_
    · change ( t11.pc, _) = _
      rw [pc19]
      rfl
    have pc20 : t12.pc = base + BitVec.ofNat 64 (4 * 20) := by
      change t11.pc + 4#64 = _
      rw [pc19, BitVec.add_assoc]
      rfl
    refine atSite (s := t12) 20 entry.loaded entry.running pc20 (by trivial) ?_ e20 ?_
    · change ( t12.pc, _) = _
      rw [pc20]
      rfl
    have pc21 : t13.pc = base + BitVec.ofNat 64 (4 * 21) := by
      change t12.pc + 4#64 = _
      rw [pc20, BitVec.add_assoc]
      rfl
    refine atSite (s := t13) 21 entry.loaded entry.running pc21 (by trivial) ?_ e21 ?_
    · change ( t13.pc, _) = _
      rw [pc21]
      rfl
    have pc22 : t14.pc = base + BitVec.ofNat 64 (4 * 22) := by
      change t13.pc + 4#64 = _
      rw [pc21, BitVec.add_assoc]
      rfl
    refine atSite (s := t14) 22 entry.loaded entry.running pc22 (by trivial) ?_ e22 ?_
    · change ( t14.pc, _) = _
      rw [pc22]
      rfl
    have pc24 : t15.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change t14.pc + 8#64 = _
      rw [pc22, BitVec.add_assoc]
      rfl
    refine atSite (s := t15) 24 entry.loaded entry.running pc24 (by change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true; rw [BitVec.add_zero]; exact entry.outputWritable) ?_ e24 ?_
    · change ( t15.pc, _) = _
      rw [pc24]
      change (_, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [BitVec.add_zero]
      rfl
    have pc25 : t16.pc = base + BitVec.ofNat 64 (4 * 25) := by
      change t15.pc + 4#64 = _
      rw [pc24, BitVec.add_assoc]
      rfl
    refine atSite (s := t16) 25 written entry.running pc25 (by trivial) ?_ e25 ?_
    · change ( t16.pc, _) = _
      rw [pc25]
      rfl
    have pc26 : t17.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change t16.pc + 4#64 = _
      rw [pc25, BitVec.add_assoc]
      rfl
    refine atSite (s := t17) 26 written entry.running pc26 (by trivial) ?_ e26 ?_
    · change ( t17.pc, _) = _
      rw [pc26]
      rfl
    exact .done t18
  · intro i untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    simp [t18, t17, t16, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0, State.setPC, State.advancePC, State.setMem, State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, untouched.1, untouched.2.1, untouched.2.2, Ne.symm]

theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧ out.pc = s.readReg64 .lr ∧
      out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 9#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  by_cases send : kind s = 1
  · exact executeSend base s entry send
  by_cases stream : kind s = 7
  · exact executeStream base s entry stream
  by_cases wake : kind s = 2
  · exact executeWakeup base s entry wake
  by_cases connected : kind s = 3
  · exact executeConnected base s entry connected
  by_cases failed : kind s = 4
  · exact executeDialFailed base s entry failed
  by_cases closed : kind s = 5
  · exact executeClosed base s entry closed
  exact executeRemaining base s entry send wake connected failed closed stream

end Libp2p.QuicNeed.ARM64
