import Models.VarintPutARM64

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

end Libp2p.VarintPut.ARM64
