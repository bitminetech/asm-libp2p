import Models.VarintPutARM64
import Proofs.VarintPut
import Std.Tactic

namespace Libp2p.VarintPut.ARM64

open Arm64

/-- Under the loader assumption, instruction fetch uses the decoded word at
    each site in the candidate image. -/
theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin image.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode image[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decodes
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

/-- Executing the first instruction reads the caller's u64 input. -/
theorem eval_load_input (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  have grant : s.mem.canRead (s.readReg64 .x0 + (0 : BitVec 64)) 8 = true := by
    simpa using readable
  change (if !(s.mem.canRead (s.readReg64 .x0 + (0 : BitVec 64)) 8) then _ else _) = _
  rw [grant]
  simp [Memory.readSized, State.writeReg]

theorem first_step (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (entry : s.pc = base) (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    Step (program base) s
      ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC) := by
  rw [← eval_load_input base s readable]
  apply Step.exec running
  rw [entry]
  simpa [instructions] using fetch_instruction loaded ⟨0, by decide⟩

/-- The pair store initializes the complete fixed byte field to zero. -/
theorem eval_zero_output (base : BitVec 64) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x1 + 8) 0).write64
        (s.readReg64 .x1 + 8 + 8#64) 0)).advancePC := by
  change (if !(s.mem.canWrite _ 8 && s.mem.canWrite _ 8) then _ else _) = _
  dsimp only
  rw [first, second]
  rfl

theorem zero_output_step (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (site : s.pc = base + 4#64)
    (first : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true) :
    Step (program base) s
      ((s.setMem ((s.mem.write64 (s.readReg64 .x1 + 8) 0).write64
        (s.readReg64 .x1 + 8 + 8#64) 0)).advancePC) := by
  rw [← eval_zero_output base s first second]
  apply Step.exec running
  rw [site]
  simpa [instructions] using fetch_instruction loaded ⟨1, by decide⟩

theorem eval_continuation_bit (base : BitVec 64) (s : State) :
    (program base).evalInst (.logicalImm .W64 .ORR .x0 .x2 128) s =
      (s.writeReg64 .x0 (s.readReg64 .x2 ||| 128)).advancePC := by
  rfl

theorem eval_shift_value (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) s =
      (s.writeReg64 .x2 (s.readReg64 .x2 >>> 7)).advancePC := by
  rfl

theorem eval_store_byte (base : BitVec 64) (s : State) (source : Reg)
    (writable : s.mem.canWrite (s.readReg64 .x3) 1 = true) :
    (program base).evalInst (.str .B8 source (.PostIndex .x3 1)) s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x3)
        ((s.readReg64 source).truncate 8))).writeReg64 .x3 (s.readReg64 .x3 + 1)).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x3) 1 then _ else _) = _
  rw [writable]
  rfl

def compareFlags (a b : BitVec 64) : PState :=
  (AddWithCarry64 a (~~~b) true).2

theorem compare_carry (a b : BitVec 64) :
    (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem eval_compare_value (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s =
      (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := by
  rfl

theorem eval_branch_low (base : BitVec 64) (s : State) (value : BitVec 64)
    (flags : s.pstate = compareFlags value 128) :
    (program base).evalInst (.bCond .CC 20) s =
      (if value.toNat < 128 then s.setPC (s.pc + 20) else s.advancePC) := by
  change (if !s.pstate.c then _ else _) = _
  rw [flags, compare_carry]
  by_cases below : value.toNat < 128
  · simp [below, show ¬ 128 ≤ value.toNat by omega]
  · simp [below, show 128 ≤ value.toNat by omega]

/-- A complete continuing loop iteration in the pinned ISA model. -/
def iteration (base : BitVec 64) (s : State) : State :=
  [.addSubImm .W64 .SUBS .xzr .x2 128 false, .bCond .CC 20,
   .logicalImm .W64 .ORR .x0 .x2 128, .str .B8 .x0 (.PostIndex .x3 1),
   .bitfield .W64 .UBFM .x2 .x2 7 63, .b (-20)].foldl
    (fun state instruction => (program base).evalInst instruction state) s

theorem iteration_effect (base : BitVec 64) (s : State)
    (more : 128 ≤ (s.readReg64 .x2).toNat)
    (writable : s.mem.canWrite (s.readReg64 .x3) 1 = true) :
    let t := iteration base s
    t.mem = s.mem.write8 (s.readReg64 .x3) (((s.readReg64 .x2) ||| 128).truncate 8) ∧
    t.readReg64 .x3 = s.readReg64 .x3 + 1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 >>> 7 ∧
    t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    t.pc = s.pc ∧ t.sp = s.sp ∧ t.status = s.status := by
  let compared := (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC
  have branch : (program base).evalInst (.bCond .CC 20) compared = compared.advancePC := by
    rw [eval_branch_low _ _ (s.readReg64 .x2) (by rfl)]
    simp [show ¬ (s.readReg64 .x2).toNat < 128 by omega]
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  rw [eval_compare_value, branch, eval_continuation_bit, eval_store_byte, eval_shift_value]
  · have retPC (pc : BitVec 64) : pc + 4 + 4 + 4 + 4 + 4 + (-20) = pc := by bv_decide
    simp only [Program.evalInst, execInstWithSvc, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, State.setPC, RegFile.read, RegFile.write]
    dsimp [compared, State.setPState, State.advancePC, State.setPC]
    exact ⟨rfl, rfl, rfl, rfl, rfl, retPC _, rfl, rfl⟩
  · simpa [compared, State.readReg64, State.writeReg64, State.setPState, State.advancePC,
      State.setPC, RegFile.read, RegFile.write] using writable

/-- The byte of a continuing ARM64 iteration is the EthLib continuation
    byte for the value held at the loop head. -/
theorem iteration_byte_ethlib (base : BitVec 64) (s : State)
    (more : 128 ≤ (s.readReg64 .x2).toNat)
    (writable : s.mem.canWrite (s.readReg64 .x3) 1 = true) :
    (iteration base s).mem = s.mem.write8 (s.readReg64 .x3)
      (BitVec.ofNat 8 ((s.readReg64 .x2).toNat % 128 + 128)) := by
  rw [← Libp2p.VarintPut.continued_store_ethlib]
  exact (iteration_effect base s more writable).1

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem eval_sub_gpr (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB .x3 .x3 .x1 .LSL 0) s =
      (s.writeReg64 .x3 (s.readReg64 .x3 - s.readReg64 .x1)).advancePC := by
  change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3)
    (~~~(s.readReg64 .x1 <<< (0 : Nat))) true).1).advancePC = _
  rw [BitVec.shiftLeft_zero, subtract]

theorem eval_sub_eight (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) s =
      (s.writeReg64 .x3 (s.readReg64 .x3 - 8#64)).advancePC := by
  change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3) (~~~(8#64)) true).1).advancePC = _
  rw [subtract]

theorem eval_store_length (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true) :
    (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1 + 0#64) (s.readReg64 .x3))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 .x1 + 0#64) 8) then _ else _) = _
  rw [writable]
  rfl

def finish (base : BitVec 64) (s : State) : State :=
  [.addSubImm .W64 .SUBS .xzr .x2 128 false, .bCond .CC 20,
   .str .B8 .x2 (.PostIndex .x3 1),
   .addSubShift .W64 .SUB .x3 .x3 .x1 .LSL 0,
   .addSubImm .W64 .SUB .x3 .x3 8 false, .str .X64 .x3 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr].foldl
    (fun state instruction => (program base).evalInst instruction state) s

private theorem write8_canWrite (m : Memory) (p q : BitVec 64) (b : BitVec 8) (n : Nat) :
    (m.write8 p b).canWrite q n = m.canWrite q n := by
  have perm (a : BitVec 64) : (m.write8 p b).perm a = m.perm a := by
    by_cases eq : a = p
    · subst a
      simp only [Memory.perm, Memory.write8, Memory.rawPerm]
      cases m.cells p with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission <;> rfl
    · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    unfold Memory.canWrite at ih ⊢
    simp only [Memory.allPerm, perm, ih]

theorem finish_effect (base : BitVec 64) (s : State)
    (last : (s.readReg64 .x2).toNat < 128)
    (writableByte : s.mem.canWrite (s.readReg64 .x3) 1 = true)
    (writableLength : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true) :
    let t := finish base s
    t.mem = (s.mem.write8 (s.readReg64 .x3) ((s.readReg64 .x2).truncate 8)).write64
      (s.readReg64 .x1) (s.readReg64 .x3 + 1 - s.readReg64 .x1 - 8#64) ∧
    t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧
    t.sp = s.sp ∧ t.status = s.status := by
  let compared := (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC
  have branch : (program base).evalInst (.bCond .CC 20) compared =
      compared.setPC (compared.pc + 20) := by
    rw [eval_branch_low _ _ (s.readReg64 .x2) (by rfl)]
    simp [last]
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  rw [eval_compare_value, branch, eval_store_byte, eval_sub_gpr, eval_sub_eight, eval_store_length]
  · simp only [Program.evalInst, execInstWithSvc, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, State.setPC, RegFile.read, RegFile.write]
    simp [compared, State.setPState, State.advancePC, State.writeReg, State.writeReg64,
      RegFile.write]
  · simpa [compared, State.readReg64, State.writeReg64, State.setPState, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write, write8_canWrite] using writableLength
  · simpa [compared, State.readReg64, State.writeReg64, State.setPState, State.advancePC,
      State.setPC, RegFile.read, RegFile.write] using writableByte

/-- Execute a bounded number of continuation iterations and the final path. -/
def executeLoop (base : BitVec 64) : Nat → State → State
  | 0, s => finish base s
  | fuel + 1, s =>
      if (s.readReg64 .x2).toNat < 128 then finish base s
      else executeLoop base fuel (iteration base s)

set_option maxHeartbeats 200000 in
theorem executeLoop_effect (base : BitVec 64) (fuel : Nat) (s : State)
    (enough : ((s.readReg64 .x2) >>> (7 * fuel)).toNat < 128)
    (bytesWritable : ∀ i, i ≤ fuel →
      s.mem.canWrite (s.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true) :
    let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) (s.readReg64 .x2)
    let t := executeLoop base fuel s
    t.mem = (s.mem.writeBytes (s.readReg64 .x3) bytes).write64 (s.readReg64 .x1)
      (s.readReg64 .x3 + BitVec.ofNat 64 bytes.length - s.readReg64 .x1 - 8#64) ∧
    t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status := by
  induction fuel generalizing s with
  | zero =>
    have last : (s.readReg64 .x2).toNat < 128 := by simpa using enough
    have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
    simpa [executeLoop, Libp2p.VarintPut.machineBytes, last, Memory.writeBytes] using
      finish_effect base s last byte lengthWritable
  | succ fuel ih =>
    by_cases last : (s.readReg64 .x2).toNat < 128
    · have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
      simpa [executeLoop, Libp2p.VarintPut.machineBytes, last, Memory.writeBytes] using
        finish_effect base s last byte lengthWritable
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
      generalize hmid : iteration base s = mid
      have effect := iteration_effect base s more byte
      rw [hmid] at effect
      obtain ⟨mem, cursor, value, output, link, pc, stack, status⟩ := effect
      have enough' : ((mid.readReg64 .x2) >>> (7 * fuel)).toNat < 128 := by
        rw [show mid.readReg64 .x2 = s.readReg64 .x2 >>> 7 from value,
          ← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have bytes' : ∀ i, i ≤ fuel → mid.mem.canWrite (mid.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
        intro i hi
        rw [show mid.mem = _ from mem, show mid.readReg64 .x3 = _ from cursor, write8_canWrite]
        have grant := bytesWritable (i + 1) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm] using grant
      have length' : mid.mem.canWrite (mid.readReg64 .x1 + 0#64) 8 = true := by
        rw [show mid.mem = _ from mem, show mid.readReg64 .x1 = _ from output, write8_canWrite]
        exact lengthWritable
      have result := ih mid enough' bytes' length'
      change mid.mem = _ at mem
      change mid.readReg64 .x3 = _ at cursor
      change mid.readReg64 .x2 = _ at value
      change mid.readReg64 .x1 = _ at output
      change mid.readReg64 .lr = _ at link
      change mid.sp = _ at stack
      change mid.status = _ at status
      rw [mem, cursor, value, output, link, stack, status] at result
      simp only [executeLoop, last, if_false, Libp2p.VarintPut.machineBytes, List.length_cons,
        Memory.writeBytes]
      rw [hmid]
      have count (n : Nat) : s.readReg64 .x3 + BitVec.ofNat 64 (n + 1) =
          s.readReg64 .x3 + 1 + BitVec.ofNat 64 n := by
        simp only [BitVec.ofNat_add]
        rw [BitVec.add_comm (BitVec.ofNat 64 n), ← BitVec.add_assoc]
        rfl
      have count' := count (Libp2p.VarintPut.machineBytes (fuel + 1) (s.readReg64 .x2 >>> 7)).length
      simp only [Libp2p.VarintPut.machineBytes] at count'
      rw [count']
      simp only [Libp2p.VarintPut.machineBytes] at result
      exact result

/-- The bounded decoded-instruction loop produces the complete EthLib byte
    reference and length for every u64. This theorem concerns `evalInst`;
    instruction-fetch replay and the full callable contract are separate. -/
theorem executeLoop_reference (base : BitVec 64) (s : State)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true) :
    let bytes := (Libp2p.VarintPut.reference (UInt64.ofBitVec (s.readReg64 .x2))).map UInt8.toBitVec
    let t := executeLoop base 9 s
    t.mem = (s.mem.writeBytes (s.readReg64 .x3) bytes).write64 (s.readReg64 .x1)
      (s.readReg64 .x3 + BitVec.ofNat 64 bytes.length - s.readReg64 .x1 - 8#64) ∧
    t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status := by
  have enough : ((s.readReg64 .x2) >>> (7 * 9)).toNat < 128 := by
    exact Libp2p.VarintPut.terminal_after_nine_shifts _
  have result := executeLoop_effect base 9 s enough bytesWritable lengthWritable
  rw [Libp2p.VarintPut.machineBytes_eq_reference (UInt64.ofBitVec (s.readReg64 .x2))] at result
  exact result

private theorem add_exact (a b : BitVec 64) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem eval_output_cursor (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x3 .x1 8 false) s =
      (s.writeReg64 .x3 (s.readReg64 .x1 + 8)).advancePC := by
  change (s.writeReg64 .x3 (evalAddSub .W64 .ADD (s.readReg64 .x1) 8 none).1).advancePC = _
  rw [add_exact]

def enter (base : BitVec 64) (s : State) : State :=
  [.ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .stp .W64 .xzr .xzr (.Offset .x1 8),
   .addSubImm .W64 .ADD .x3 .x1 8 false].foldl
    (fun state instruction => (program base).evalInst instruction state) s

theorem enter_effect (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true) :
    let t := enter base s
    t.mem = (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0 ∧
    t.readReg64 .x2 = s.mem.read64 (s.readReg64 .x0) ∧
    t.readReg64 .x3 = s.readReg64 .x1 + 8 ∧
    t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    t.sp = s.sp ∧ t.status = s.status := by
  unfold enter
  simp only [List.foldl_cons, List.foldl_nil]
  rw [eval_load_input _ _ readable, eval_zero_output, eval_output_cursor]
  · simp [State.readReg64, State.writeReg64, State.setMem, State.advancePC,
      RegFile.read, RegFile.write]
  · simpa [State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write] using writeFirst
  · simpa [State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write] using writeSecond

private theorem write64_canWrite (m : Memory) (p q : BitVec 64) (v : BitVec 64) (n : Nat) :
    (m.write64 p v).canWrite q n = m.canWrite q n := by
  simp only [Memory.write64, write8_canWrite]

private theorem encoded_length_address (output length : BitVec 64) :
    output + 8 + length - output - 8#64 = length := by
  change output + 8#64 + length - output - 8#64 = length
  rw [BitVec.sub_sub, BitVec.add_comm (output + 8#64) length, BitVec.add_sub_cancel]

/-- Entry plus the bounded decoded loop produces the entire fixed-output
    result. Fetch replay, confidentiality and frame safety remain separate. -/
theorem decoded_execution_reference (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true) :
    let value := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0
    let t := executeLoop base 9 (enter base s)
    t.mem = (cleared.writeBytes (s.readReg64 .x1 + 8) bytes).write64
      (s.readReg64 .x1) (BitVec.ofNat 64 bytes.length) ∧
    t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status := by
  generalize he : enter base s = entered
  have effect := enter_effect base s readable writeFirst writeSecond
  rw [he] at effect
  obtain ⟨mem, value, cursor, output, link, stack, status⟩ := effect
  have bytes' : ∀ i, i ≤ 9 → entered.mem.canWrite (entered.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    rw [mem, cursor, write64_canWrite, write64_canWrite]
    exact bytesWritable i hi
  have length' : entered.mem.canWrite (entered.readReg64 .x1 + 0#64) 8 = true := by
    rw [mem, output, write64_canWrite, write64_canWrite]
    exact lengthWritable
  have result := executeLoop_reference base entered bytes' length'
  rw [mem, value, cursor, output, link, stack, status] at result
  simpa only [encoded_length_address] using result

end Libp2p.VarintPut.ARM64
