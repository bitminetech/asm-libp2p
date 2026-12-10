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
    t.pc = s.pc + 12#64 ∧ t.sp = s.sp ∧ t.status = s.status := by
  unfold enter
  simp only [List.foldl_cons, List.foldl_nil]
  rw [eval_load_input _ _ readable, eval_zero_output, eval_output_cursor]
  · simp [State.readReg64, State.writeReg64, State.setMem, State.advancePC,
      RegFile.read, RegFile.write, BitVec.add_assoc]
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
  obtain ⟨mem, value, cursor, output, link, pc, stack, status⟩ := effect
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

/-- Exact retired instruction steps, without a trace projection. -/
inductive Runs (prog : Program) : Nat → State → State → Prop where
  | refl (s : State) : Runs prog 0 s s
  | step {s t u : State} {n : Nat} : Step prog s t → Runs prog n t u → Runs prog (n + 1) s u

theorem stepAt {base : BitVec 64} {s : State} (i : Fin image.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (address : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [address]
  exact fetch_instruction loaded i

/-- The three setup instructions retire from the loaded image. `loadedAfter`
    is a temporary premise to be discharged from output/code separation. -/
theorem enter_steps (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (loadedAfter : HasImage base ((s.mem.write64 (s.readReg64 .x1 + 8) 0).write64
      (s.readReg64 .x1 + 8 + 8#64) 0)) :
    Runs (program base) 3 s (enter base s) := by
  let one := (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s
  let two := (program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one
  let three := (program base).evalInst (.addSubImm .W64 .ADD .x3 .x1 8 false) two
  have oneEq : one = (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC :=
    eval_load_input base s readable
  have onePC : one.pc = base + 4#64 := by
    rw [oneEq]
    change s.pc + 4#64 = _
    rw [entry]
  have oneMem : one.mem = s.mem := by rw [oneEq]; rfl
  have oneRun : one.status = .Running := by rw [oneEq]; exact running
  have oneOutput : one.readReg64 .x1 = s.readReg64 .x1 := by
    rw [oneEq]
    rfl
  have firstGrant : one.mem.canWrite (one.readReg64 .x1 + 8) 8 = true := by rwa [oneMem, oneOutput]
  have secondGrant : one.mem.canWrite (one.readReg64 .x1 + 8 + 8#64) 8 = true := by rwa [oneMem, oneOutput]
  have twoEq := eval_zero_output base one firstGrant secondGrant
  have twoPC : two.pc = base + 8#64 := by
    change ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one).pc = _
    rw [twoEq]
    change one.pc + 4#64 = _
    rw [onePC, BitVec.add_assoc]
    rfl
  have twoMem : two.mem = (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0 := by
    change ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one).mem = _
    rw [twoEq]
    change (one.mem.write64 (one.readReg64 .x1 + 8) 0).write64 (one.readReg64 .x1 + 8 + 8#64) 0 = _
    rw [oneMem, oneOutput]
  have twoRun : two.status = .Running := by
    change ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one).status = _
    rw [twoEq]
    exact oneRun
  have step0 : Step (program base) s one := by
    exact stepAt ⟨0, by decide⟩ loaded running (by simpa using entry)
  have step1 : Step (program base) one two := by
    exact stepAt ⟨1, by decide⟩ (by rwa [oneMem]) oneRun (by simpa using onePC)
  have step2 : Step (program base) two three := by
    exact stepAt ⟨2, by decide⟩ (by rwa [twoMem]) twoRun (by simpa using twoPC)
  change Runs (program base) 3 s three
  exact .step step0 (.step step1 (.step step2 (.refl _)))

/-- A byte write disjoint from the image preserves its loaded-code identity. -/
theorem preserve_image_byte {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 60 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have apart' (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 15 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, apart' j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = image[i.val]
  have execSame : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have wordSame : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, execSame.trans executable, wordSame.trans word⟩

theorem preserve_image_word {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 60 →
      pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
  unfold Memory.write64
  apply preserve_image_byte
  apply preserve_image_byte
  apply preserve_image_byte
  apply preserve_image_byte
  apply preserve_image_byte
  apply preserve_image_byte
  apply preserve_image_byte
  apply preserve_image_byte
  · exact loaded
  all_goals
    intro j hj
    first
    | exact apart 0 (by decide) j hj
    | exact apart 1 (by decide) j hj
    | exact apart 2 (by decide) j hj
    | exact apart 3 (by decide) j hj
    | exact apart 4 (by decide) j hj
    | exact apart 5 (by decide) j hj
    | exact apart 6 (by decide) j hj
    | exact apart 7 (by decide) j hj

theorem preserve_image_cleared {base output : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      output + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    HasImage base ((m.write64 (output + 8) 0).write64 (output + 8 + 8#64) 0) := by
  apply preserve_image_word
  · apply preserve_image_word loaded
    intro i hi j hj
    have h := apart (8 + i) (by omega) j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
  · intro i hi j hj
    have h := apart (16 + i) (by omega) j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using h

theorem enter_steps_safe (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    Runs (program base) 3 s (enter base s) :=
  enter_steps base s loaded running entry readable writeFirst writeSecond
    (preserve_image_cleared loaded apart)

/-- Six actual steps execute one continuing loop iteration. -/
theorem iteration_steps (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 12#64)
    (more : 128 ≤ (s.readReg64 .x2).toNat)
    (writable : s.mem.canWrite (s.readReg64 .x3) 1 = true)
    (apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j) :
    Runs (program base) 6 s (iteration base s) := by
  let p := program base
  let a := p.evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := p.evalInst (.bCond .CC 20) a
  let c := p.evalInst (.logicalImm .W64 .ORR .x0 .x2 128) b
  let d := p.evalInst (.str .B8 .x0 (.PostIndex .x3 1)) c
  let e := p.evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) d
  let f := p.evalInst (.b (-20)) e
  have aEq : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := eval_compare_value base s
  have bEq : b = a.advancePC := by
    change (program base).evalInst (.bCond .CC 20) a = _
    rw [eval_branch_low _ _ (s.readReg64 .x2) (by rw [aEq]; rfl)]
    simp [show ¬ (s.readReg64 .x2).toNat < 128 by omega]
  have cEq : c = (b.writeReg64 .x0 (b.readReg64 .x2 ||| 128)).advancePC := eval_continuation_bit base b
  have aPC : a.pc = base + 16#64 := by rw [aEq]; change s.pc + 4#64 = _; rw [head, BitVec.add_assoc]; rfl
  have bPC : b.pc = base + 20#64 := by rw [bEq]; change a.pc + 4#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have cPC : c.pc = base + 24#64 := by rw [cEq]; change b.pc + 4#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have aMem : a.mem = s.mem := by rw [aEq]; rfl
  have bMem : b.mem = s.mem := by rw [bEq]; exact aMem
  have cMem : c.mem = s.mem := by rw [cEq]; exact bMem
  have aRun : a.status = .Running := by rw [aEq]; exact running
  have bRun : b.status = .Running := by rw [bEq]; exact aRun
  have cRun : c.status = .Running := by rw [cEq]; exact bRun
  have cCursor : c.readReg64 .x3 = s.readReg64 .x3 := by rw [cEq, bEq, aEq]; rfl
  have cWritable : c.mem.canWrite (c.readReg64 .x3) 1 = true := by rwa [cMem, cCursor]
  have dEq : d = ((c.setMem (c.mem.write8 (c.readReg64 .x3)
      ((c.readReg64 .x0).truncate 8))).writeReg64 .x3 (c.readReg64 .x3 + 1)).advancePC :=
    eval_store_byte base c .x0 cWritable
  have dPC : d.pc = base + 28#64 := by rw [dEq]; change c.pc + 4#64 = _; rw [cPC, BitVec.add_assoc]; rfl
  have dMem : d.mem = s.mem.write8 (s.readReg64 .x3) ((c.readReg64 .x0).truncate 8) := by
    rw [dEq]; change c.mem.write8 (c.readReg64 .x3) _ = _; rw [cMem, cCursor]
  have dRun : d.status = .Running := by rw [dEq]; exact cRun
  have dLoaded : HasImage base d.mem := by rw [dMem]; exact preserve_image_byte loaded apart _
  have eEq : e = (d.writeReg64 .x2 (d.readReg64 .x2 >>> 7)).advancePC := eval_shift_value base d
  have ePC : e.pc = base + 32#64 := by rw [eEq]; change d.pc + 4#64 = _; rw [dPC, BitVec.add_assoc]; rfl
  have eMem : e.mem = d.mem := by rw [eEq]; rfl
  have eRun : e.status = .Running := by rw [eEq]; exact dRun
  have s0 : Step p s a := stepAt ⟨3, by decide⟩ loaded running (by simpa using head)
  have s1 : Step p a b := stepAt ⟨4, by decide⟩ (by rwa [aMem]) aRun (by simpa using aPC)
  have s2 : Step p b c := stepAt ⟨5, by decide⟩ (by rwa [bMem]) bRun (by simpa using bPC)
  have s3 : Step p c d := stepAt ⟨6, by decide⟩ (by rwa [cMem]) cRun (by simpa using cPC)
  have s4 : Step p d e := stepAt ⟨7, by decide⟩ dLoaded dRun (by simpa using dPC)
  have s5 : Step p e f := stepAt ⟨8, by decide⟩ (by rwa [eMem]) eRun (by simpa using ePC)
  change Runs p 6 s f
  exact .step s0 (.step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.refl _))))))

set_option maxHeartbeats 1000000 in
/-- The terminating branch, final byte, length store and return retire. -/
theorem finish_steps (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 12#64) (last : (s.readReg64 .x2).toNat < 128)
    (writableByte : s.mem.canWrite (s.readReg64 .x3) 1 = true)
    (writableLength : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apartByte : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j)
    (apartLength : ∀ i, i < 8 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    Runs (program base) 8 s (finish base s) := by
  let p := program base
  let a := p.evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := p.evalInst (.bCond .CC 20) a
  let c := p.evalInst (.str .B8 .x2 (.PostIndex .x3 1)) b
  let d := p.evalInst (.addSubShift .W64 .SUB .x3 .x3 .x1 .LSL 0) c
  let e := p.evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) d
  let f := p.evalInst (.str .X64 .x3 (.Offset .x1 0)) e
  let g := p.evalInst (.moveWide .W64 .MOVZ .x0 0 0) f
  let h := p.evalInst (.ret .lr) g
  have aEq : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := eval_compare_value base s
  have bEq : b = a.setPC (a.pc + 20) := by
    change (program base).evalInst (.bCond .CC 20) a = _
    rw [eval_branch_low _ _ (s.readReg64 .x2) (by rw [aEq]; rfl)]
    simp [last]
  have aPC : a.pc = base + 16#64 := by rw [aEq]; change s.pc + 4#64 = _; rw [head, BitVec.add_assoc]; rfl
  have bPC : b.pc = base + 36#64 := by rw [bEq]; change a.pc + 20#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have aMem : a.mem = s.mem := by rw [aEq]; rfl
  have bMem : b.mem = s.mem := by rw [bEq]; exact aMem
  have aRun : a.status = .Running := by rw [aEq]; exact running
  have bRun : b.status = .Running := by rw [bEq]; exact aRun
  have bCursor : b.readReg64 .x3 = s.readReg64 .x3 := by rw [bEq, aEq]; rfl
  have bOutput : b.readReg64 .x1 = s.readReg64 .x1 := by rw [bEq, aEq]; rfl
  have bWritable : b.mem.canWrite (b.readReg64 .x3) 1 = true := by rwa [bMem, bCursor]
  have cEq : c = ((b.setMem (b.mem.write8 (b.readReg64 .x3)
      ((b.readReg64 .x2).truncate 8))).writeReg64 .x3 (b.readReg64 .x3 + 1)).advancePC :=
    eval_store_byte base b .x2 bWritable
  have cPC : c.pc = base + 40#64 := by rw [cEq]; change b.pc + 4#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have cMem : c.mem = s.mem.write8 (s.readReg64 .x3) ((b.readReg64 .x2).truncate 8) := by
    rw [cEq]; change b.mem.write8 (b.readReg64 .x3) _ = _; rw [bMem, bCursor]
  have cOutput : c.readReg64 .x1 = s.readReg64 .x1 := by rw [cEq]; exact bOutput
  have cRun : c.status = .Running := by rw [cEq]; exact bRun
  have cLoaded : HasImage base c.mem := by rw [cMem]; exact preserve_image_byte loaded apartByte _
  have dEq : d = (c.writeReg64 .x3 (c.readReg64 .x3 - c.readReg64 .x1)).advancePC := eval_sub_gpr base c
  have dPC : d.pc = base + 44#64 := by rw [dEq]; change c.pc + 4#64 = _; rw [cPC, BitVec.add_assoc]; rfl
  have dMem : d.mem = c.mem := by rw [dEq]; rfl
  have dOutput : d.readReg64 .x1 = s.readReg64 .x1 := by rw [dEq]; exact cOutput
  have dRun : d.status = .Running := by rw [dEq]; exact cRun
  have eEq : e = (d.writeReg64 .x3 (d.readReg64 .x3 - 8#64)).advancePC := eval_sub_eight base d
  have ePC : e.pc = base + 48#64 := by rw [eEq]; change d.pc + 4#64 = _; rw [dPC, BitVec.add_assoc]; rfl
  have eMem : e.mem = c.mem := by rw [eEq]; exact dMem
  have eOutput : e.readReg64 .x1 = s.readReg64 .x1 := by rw [eEq]; exact dOutput
  have eRun : e.status = .Running := by rw [eEq]; exact dRun
  have eWritable : e.mem.canWrite (e.readReg64 .x1 + 0#64) 8 = true := by
    rw [eMem, cMem, eOutput, write8_canWrite]
    exact writableLength
  have fEq : f = (e.setMem (e.mem.write64 (e.readReg64 .x1 + 0#64) (e.readReg64 .x3))).advancePC :=
    eval_store_length base e eWritable
  have fPC : f.pc = base + 52#64 := by rw [fEq]; change e.pc + 4#64 = _; rw [ePC, BitVec.add_assoc]; rfl
  have fMem : f.mem = c.mem.write64 (s.readReg64 .x1 + 0#64) (e.readReg64 .x3) := by
    rw [fEq]; change e.mem.write64 (e.readReg64 .x1 + 0#64) _ = _; rw [eMem, eOutput]
  have fRun : f.status = .Running := by rw [fEq]; exact eRun
  have fLoaded : HasImage base f.mem := by
    rw [fMem, BitVec.add_zero]
    exact preserve_image_word cLoaded apartLength _
  have gPC : g.pc = base + 56#64 := by change f.pc + 4#64 = _; rw [fPC, BitVec.add_assoc]; rfl
  have gMem : g.mem = f.mem := rfl
  have gRun : g.status = .Running := fRun
  have s0 : Step p s a := stepAt ⟨3, by decide⟩ loaded running (by simpa using head)
  have s1 : Step p a b := stepAt ⟨4, by decide⟩ (by rwa [aMem]) aRun (by simpa using aPC)
  have s2 : Step p b c := stepAt ⟨9, by decide⟩ (by rwa [bMem]) bRun (by simpa using bPC)
  have s3 : Step p c d := stepAt ⟨10, by decide⟩ cLoaded cRun (by simpa using cPC)
  have s4 : Step p d e := stepAt ⟨11, by decide⟩ (by rwa [dMem]) dRun (by simpa using dPC)
  have s5 : Step p e f := stepAt ⟨12, by decide⟩ (by rwa [eMem]) eRun (by simpa using ePC)
  have s6 : Step p f g := stepAt ⟨13, by decide⟩ fLoaded fRun (by simpa using fPC)
  have s7 : Step p g h := stepAt ⟨14, by decide⟩ (by rwa [gMem]) gRun (by simpa using gPC)
  change Runs p 8 s h
  exact .step s0 (.step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6 (.step s7 (.refl _))))))))

theorem Runs.append {prog : Program} {s t u : State} {n m : Nat}
    (first : Runs prog n s t) (second : Runs prog m t u) : Runs prog (m + n) s u := by
  induction first with
  | refl => exact second
  | step transition _ ih => exact .step transition (ih second)

set_option maxHeartbeats 1000000 in
/-- The bounded decoded loop is a genuine finite ISA execution, assuming the
    output write addresses are disjoint from the loaded instruction image. -/
theorem executeLoop_steps (base : BitVec 64) (fuel : Nat) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 12#64)
    (enough : ((s.readReg64 .x2) >>> (7 * fuel)).toNat < 128)
    (bytesWritable : ∀ i, i ≤ fuel → s.mem.canWrite (s.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (bytesApart : ∀ i, i ≤ fuel → ∀ j, j < 60 →
      s.readReg64 .x3 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (lengthApart : ∀ i, i < 8 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    ∃ steps, steps ≤ 6 * fuel + 8 ∧ Runs (program base) steps s (executeLoop base fuel s) := by
  induction fuel generalizing s with
  | zero =>
    have last : (s.readReg64 .x2).toNat < 128 := by simpa using enough
    have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
    have apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j := by
      intro j hj
      simpa using bytesApart 0 (by omega) j hj
    exact ⟨8, by omega, finish_steps base s loaded running head last byte lengthWritable apart lengthApart⟩
  | succ fuel ih =>
    by_cases last : (s.readReg64 .x2).toNat < 128
    · have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
      have apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j := by
        intro j hj
        simpa using bytesApart 0 (by omega) j hj
      refine ⟨8, by omega, ?_⟩
      simpa [executeLoop, last] using finish_steps base s loaded running head last byte lengthWritable apart lengthApart
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
      have apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j := by
        intro j hj
        simpa using bytesApart 0 (by omega) j hj
      generalize hmid : iteration base s = mid
      have effect := iteration_effect base s more byte
      rw [hmid] at effect
      obtain ⟨mem, cursor, value, output, link, pc, stack, status⟩ := effect
      have steps := iteration_steps base s loaded running head more byte apart
      rw [hmid] at steps
      have loaded' : HasImage base mid.mem := by rw [mem]; exact preserve_image_byte loaded apart _
      have running' : mid.status = .Running := by rwa [status]
      have head' : mid.pc = base + 12#64 := by rwa [pc]
      have enough' : ((mid.readReg64 .x2) >>> (7 * fuel)).toNat < 128 := by
        rw [value, ← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have bytes' : ∀ i, i ≤ fuel → mid.mem.canWrite (mid.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
        intro i hi
        rw [mem, cursor, write8_canWrite]
        have grant := bytesWritable (i + 1) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm] using grant
      have length' : mid.mem.canWrite (mid.readReg64 .x1 + 0#64) 8 = true := by
        rw [mem, output, write8_canWrite]
        exact lengthWritable
      have apart' : ∀ i, i ≤ fuel → ∀ j, j < 60 →
          mid.readReg64 .x3 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
        intro i hi j hj
        rw [cursor]
        have grant := bytesApart (i + 1) (by omega) j hj
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm] using grant
      have lengthApart' : ∀ i, i < 8 → ∀ j, j < 60 →
          mid.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
        simpa only [output] using lengthApart
      obtain ⟨n, bound, rest⟩ := ih mid loaded' running' head' enough' bytes' length' apart' lengthApart'
      refine ⟨n + 6, by omega, ?_⟩
      simp only [executeLoop, last, if_false, hmid]
      exact Runs.append steps rest

/-- Setup and the bounded loop execute from the loaded image to the caller's
    return PC in at most 65 modeled ISA steps. -/
theorem decoded_execution_steps (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    ∃ steps, steps ≤ 65 ∧ Runs (program base) steps s (executeLoop base 9 (enter base s)) := by
  generalize he : enter base s = entered
  have effect := enter_effect base s readable writeFirst writeSecond
  rw [he] at effect
  obtain ⟨mem, value, cursor, output, link, pc, stack, status⟩ := effect
  have first := enter_steps_safe base s loaded running entry readable writeFirst writeSecond apart
  rw [he] at first
  have loaded' : HasImage base entered.mem := by rw [mem]; exact preserve_image_cleared loaded apart
  have running' : entered.status = .Running := by rwa [status]
  have head' : entered.pc = base + 12#64 := by rw [pc, entry]
  have enough : ((entered.readReg64 .x2) >>> (7 * 9)).toNat < 128 := by
    exact Libp2p.VarintPut.terminal_after_nine_shifts _
  have bytes' : ∀ i, i ≤ 9 → entered.mem.canWrite (entered.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    rw [mem, cursor, write64_canWrite, write64_canWrite]
    exact bytesWritable i hi
  have length' : entered.mem.canWrite (entered.readReg64 .x1 + 0#64) 8 = true := by
    rw [mem, output, write64_canWrite, write64_canWrite]
    exact lengthWritable
  have bytesApart : ∀ i, i ≤ 9 → ∀ j, j < 60 →
      entered.readReg64 .x3 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [cursor]
    have disjoint := apart (8 + i) (by omega) j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using disjoint
  have lengthApart : ∀ i, i < 8 → ∀ j, j < 60 →
      entered.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [output]
    exact apart i (by omega) j hj
  obtain ⟨n, bound, rest⟩ := executeLoop_steps base 9 entered loaded' running' head' enough
    bytes' length' bytesApart lengthApart
  exact ⟨n + 3, by omega, Runs.append first rest⟩

/-- The actual decoded instruction steps reach the EthLib encoding result. -/
theorem actual_execution_reference (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    let value := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0
    let t := executeLoop base 9 (enter base s)
    ∃ steps, steps ≤ 65 ∧ Runs (program base) steps s t ∧
      t.mem = (cleared.writeBytes (s.readReg64 .x1 + 8) bytes).write64
        (s.readReg64 .x1) (BitVec.ofNat 64 bytes.length) ∧
      t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status := by
  obtain ⟨steps, bound, run⟩ := decoded_execution_steps base s loaded running entry
    readable writeFirst writeSecond bytesWritable lengthWritable apart
  exact ⟨steps, bound, run, decoded_execution_reference base s readable writeFirst writeSecond
    bytesWritable lengthWritable⟩

end Libp2p.VarintPut.ARM64
