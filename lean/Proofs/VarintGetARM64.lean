import Models.VarintGetARM64
import Proofs.VarintGetLoop
import Proofs.VarintPutARM64

namespace Libp2p.VarintGet.ARM64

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

theorem load_extent (base : Word) (s : State) (offset : Word) (target : Reg)
    (readable : s.mem.canRead (s.readReg64 .x1 + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset .x1 offset)) s =
      (s.writeReg64 target (s.mem.read64 (s.readReg64 .x1 + offset))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x1 + offset) 8 then _ else _) = _
  rw [readable]
  rfl

theorem load_group (base : Word) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 6) (.RegOffset .x0 .x3 .UXTX 0)) s =
      (s.writeReg64 (.gpr 6) ((s.mem.read8 (s.readReg64 .x0 + s.readReg64 .x3)).zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, extendVal,
    readable, State.writeReg, Memory.readSized]

theorem store_result (base : Word) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 5) .x3 (.Offset .x2 0)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x2) (s.readReg64 (.gpr 5))).write64
        (s.readReg64 .x2 + 8) (s.readReg64 .x3))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 .x2 + 0) 8 &&
      s.mem.canWrite (s.readReg64 .x2 + 0 + 8) 8) then _ else _) = _
  simp only [show (0 : Word) = 0#64 by rfl, BitVec.add_zero, first, second]
  rfl

theorem observed_step {base : Word} {s t : State} {event : Event}
    (observed : ObservedStep (program base) s t event) : Step (program base) s t := by
  cases observed with
  | exec running fetched _ _ => exact Step.exec running fetched

theorem observed_at {base : Word} {state : State} (site : Fin image.length)
    (loaded : HasImage base state.mem) (running : state.status = .Running)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * site.val))
    (grants : ∀ access ∈ dataAccesses state instructions[site.val], accessGranted state access) :
    ObservedStep (program base) state ((program base).evalInst instructions[site.val] state)
      (state.pc, dataAccesses state instructions[site.val]) := by
  apply ObservedStep.exec running
  · rw [pc]
    exact fetch_instruction loaded site
  · exact List.getElem_mem _
  · exact grants

theorem compare_extent (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr .x3 .x1 .LSL 0) s =
      (s.setPState (Libp2p.VarintPut.ARM64.compareFlags (s.readReg64 .x3)
        (s.readReg64 .x1))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, Libp2p.VarintPut.ARM64.compareFlags,
    State.writeReg, State.writeReg64, State.readReg, evalAddSub, shiftVal, shift64]

theorem branch_extent (base : Word) (s : State) (index extent : Word)
    (flags : s.pstate = Libp2p.VarintPut.ARM64.compareFlags index extent) :
    (program base).evalInst (.bCond .CS 80) s =
      (if extent.toNat ≤ index.toNat then s.setPC (s.pc + 80) else s.advancePC) := by
  change (if s.pstate.c then _ else _) = _
  rw [flags, Libp2p.VarintPut.ARM64.compare_carry]
  simp

theorem branch_group (base : Word) (s : State) (b : UInt8)
    (byte : s.readReg64 (.gpr 6) = b.toBitVec.zeroExtend 64) :
    (program base).evalInst (.tbz .W32 true (.gpr 6) 7 (-40)) s =
      (if b.toNat < 128 then s.advancePC else s.setPC (s.pc - 40)) := by
  have high (word : BitVec 8) : (word.zeroExtend 64)[7] = !(word < 128) := by
    bv_decide
  have below : (b.toBitVec < 128) ↔ b.toNat < 128 := by
    change b.toBitVec.toNat < 128 ↔ _
    rw [UInt8.toNat_toBitVec]
  have bit : (s.readReg64 (.gpr 6)).getLsbD 7 = !(b.toBitVec < 128) :=
    (congrArg (fun value : Word => value[7]) byte).trans (high _)
  simp only [Program.evalInst, execInstWithSvc]
  rw [bit]
  by_cases h : b.toNat < 128
  · rw [decide_eq_true (below.mpr h)]
    simp [h]
  · rw [decide_eq_false (mt below.mp h)]
    simp [h, BitVec.sub_eq_add_neg]

private theorem addNoCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  exact BitVec.add_comm _ _

theorem step_add_imm (base : Word) (s : State) (rd rn : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD rd rn imm false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 rd (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1).advancePC = _
  rw [addNoCarry]

theorem step_add_reg (base : Word) (s : State) (rd rn rm : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD rd rn rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rn + s.readReg64 rm)).advancePC := by
  change (s.writeReg64 rd (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< (0 : Nat)) false).1).advancePC = _
  rw [BitVec.shiftLeft_zero, addNoCarry]

theorem step_mask (base : Word) (s : State) (b : UInt8)
    (byte : s.readReg64 (.gpr 6) = b.toBitVec.zeroExtend 64) :
    (program base).evalInst (.logicalImm .W64 .AND (.gpr 7) (.gpr 6) 127) s =
      (s.writeReg64 (.gpr 7) (lowGroup b)).advancePC := by
  change (s.writeReg64 (.gpr 7) (s.readReg64 (.gpr 6) &&& 127)).advancePC = _
  rw [byte, lowGroup]

theorem step_shift (base : Word) (s : State) (index : Nat) (value : Word)
    (input : s.readReg64 (.gpr 7) = value)
    (amount : s.readReg64 (.gpr 4) = BitVec.ofNat 64 (7 * index)) (bound : index < 9) :
    (program base).evalInst (.dataProc2 .W64 .LSLV (.gpr 7) (.gpr 7) (.gpr 4)) s =
      (s.writeReg64 (.gpr 7) (value <<< (7 * index))).advancePC := by
  change (s.writeReg64 (.gpr 7) (s.readReg64 (.gpr 7) <<<
    ((s.readReg64 (.gpr 4)).toNat % 64))).advancePC = _
  rw [input, amount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 7 * index < 2^64),
    Nat.mod_eq_of_lt (by omega : 7 * index < 64)]

theorem loopSites_bound (slots extent : Nat) (input : List UInt8) :
    (loopSites slots extent input).length ≤ 11 * slots + 15 := by
  induction slots generalizing extent input with
  | zero =>
    cases input with
    | nil => simp [loopSites]
    | cons b rest =>
      simp only [loopSites, List.length_append, List.length_cons, List.length_nil]
      split
      · decide
      · split
        · split <;> decide
        · decide
  | succ slots ih =>
    cases input with
    | nil => simp [loopSites]
    | cons b rest =>
      simp only [loopSites, List.length_append, List.length_cons, List.length_nil]
      split
      · simp
      · have tail := ih (extent - 1) rest
        omega

theorem callSites_bound (input : List UInt8) : (callSites input).length ≤ 122 := by
  have bound := loopSites_bound 9 input.length (staged input)
  simp [callSites]
  omega

theorem loopSites_reads (slots extent : Nat) (input : List UInt8) :
    ((loopSites slots extent input).filter (· == 28)).length = reads slots input := by
  induction slots generalizing extent input with
  | zero =>
    cases input with
    | nil => simp [loopSites, reads]
    | cons b rest =>
      simp only [loopSites, reads]
      split
      · decide
      · split
        · split <;> decide
        · decide
  | succ slots ih =>
    cases input with
    | nil => simp [loopSites, reads]
    | cons b rest =>
      simp only [loopSites, reads]
      split
      · decide
      · simp [ih, Nat.add_comm]

end Libp2p.VarintGet.ARM64
