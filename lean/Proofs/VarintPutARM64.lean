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

end Libp2p.VarintPut.ARM64
