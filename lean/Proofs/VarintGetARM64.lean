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
    decide +revert +kernel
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

theorem compare_imm (base : Word) (s : State) (r : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr r imm false) s =
      (s.setPState (Libp2p.VarintPut.ARM64.compareFlags (s.readReg64 r)
        (imm.zeroExtend 64))).advancePC := by
  rfl

private theorem compare_zero (x y : BitVec 64) : (Libp2p.VarintPut.ARM64.compareFlags x y).z = (x == y) := by
  change (((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 : BitVec 64) == 0) = (x == y)
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq]
  change (1#64 + (~~~y + x) == 0#64) = (x == y)
  have identity : 1#64 + (~~~y + x) = x - y := calc
    _ = x + (~~~y + 1#64) := by ac_rfl
    _ = x - y := by rw [← BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  rw [identity]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

theorem branch_eq (base : Word) (s : State) (x y distance : Word)
    (flags : s.pstate = Libp2p.VarintPut.ARM64.compareFlags x y) :
    (program base).evalInst (.bCond .EQ distance) s =
      (if x = y then s.setPC (s.pc + distance) else s.advancePC) := by
  change (if s.pstate.z then _ else _) = _
  rw [flags]
  have zero : (Libp2p.VarintPut.ARM64.compareFlags x y).z = (x == y) :=
    compare_zero x y
  rw [zero]
  simp

theorem terminal_mask (byte : UInt8) :
    (byte.toBitVec &&& 254) = 128 ↔ byte = 128 ∨ byte = 129 := by
  have classify (value : BitVec 8) : value &&& 254 = 128 ↔ value = 128 ∨ value = 129 := by
    decide +revert +kernel
  rw [classify]
  constructor
  · intro h
    rcases h with zero | one
    · exact Or.inl (UInt8.toBitVec_inj.mp zero)
    · exact Or.inr (UInt8.toBitVec_inj.mp one)
  · intro h
    rcases h with rfl | rfl <;> decide

def accumulate (base : Word) (s : State) : State :=
  [11, 12, 13, 14].foldl
    (fun state offset => (program base).evalInst instructions[offset]! state) s

theorem accumulate_effect (base : Word) (s : State) (index : Nat) (b : UInt8)
    (byte : s.readReg64 (.gpr 6) = b.toBitVec.zeroExtend 64)
    (shift : s.readReg64 (.gpr 4) = BitVec.ofNat 64 (7 * index)) (bound : index < 9) :
    let t := accumulate base s
    t.readReg64 (.gpr 5) = addGroup b index (s.readReg64 (.gpr 5)) ∧
    t.readReg64 (.gpr 4) = s.readReg64 (.gpr 4) + 7 ∧
    t.readReg64 (.gpr 6) = s.readReg64 (.gpr 6) ∧
    t.readReg64 .x3 = s.readReg64 .x3 ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
    t.readReg64 (.gpr 8) = s.readReg64 (.gpr 8) ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.pc = s.pc + 16 := by
  unfold accumulate
  simp only [List.foldl_cons, List.foldl_nil]
  have site11 : instructions[11]! = .logicalImm .W64 .AND (.gpr 7) (.gpr 6) 127 := rfl
  have site12 : instructions[12]! = .dataProc2 .W64 .LSLV (.gpr 7) (.gpr 7) (.gpr 4) := rfl
  have site13 : instructions[13]! = .addSubShift .W64 .ADD (.gpr 5) (.gpr 5) (.gpr 7) .LSL 0 := rfl
  have site14 : instructions[14]! = .addSubImm .W64 .ADD (.gpr 4) (.gpr 4) 7 false := rfl
  rw [site11, site12, site13, site14]
  rw [step_mask _ _ b byte, step_shift _ _ index (lowGroup b) (by rfl) (by exact shift) bound,
    step_add_reg, step_add_imm]
  have sequential (pc : Word) : pc + 4 + 4 + 4 + 4 = pc + 16 := by simp only [BitVec.add_assoc] <;> rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sequential _⟩

def resultMemory (s : State) : Memory :=
  (s.mem.write64 (s.readReg64 .x2) (s.readReg64 (.gpr 5))).write64
    (s.readReg64 .x2 + 8) (s.readReg64 .x3)

def finish (base : Word) (s : State) : State :=
  [28, 29, 30].foldl (fun state offset => (program base).evalInst instructions[offset]! state) s

theorem finish_effect (base : Word) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true) :
    finish base s =
      (((s.setMem (resultMemory s)).advancePC.writeReg64 .x0 0).advancePC).setPC
        (s.readReg64 .lr) := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  have store : instructions[28]! = .stp .W64 (.gpr 5) .x3 (.Offset .x2 0) := rfl
  have status : instructions[29]! = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  have ret : instructions[30]! = .ret .lr := rfl
  rw [store, status, ret, store_result base s first second]
  rfl

private theorem write_word_frame (memory : Memory) (output address : Word) (offset : Nat)
    (value : Word) (within : offset + 8 ≤ 16)
    (apart : ∀ index < 16, address ≠ output + BitVec.ofNat 64 index) :
    (memory.write64 (output + BitVec.ofNat 64 offset) value).cells address = memory.cells address := by
  have frame (index : Nat) (hi : index < 8) (m : Memory) (b : BitVec 8) :
      (m.write8 (output + (BitVec.ofNat 64 offset + BitVec.ofNat 64 index)) b).cells address =
        m.cells address := by
    rw [← BitVec.ofNat_add]
    simp [Memory.write8, apart (offset + index) (by omega)]
  simp only [Memory.write64, BitVec.add_assoc, frame 7 (by decide), frame 6 (by decide),
    frame 5 (by decide), frame 4 (by decide), frame 3 (by decide), frame 2 (by decide),
    frame 1 (by decide), frame 0 (by decide)]

theorem result_frame (s : State) (address : Word)
    (apart : ∀ index < 16, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 index) :
    (resultMemory s).cells address = s.mem.cells address := by
  unfold resultMemory
  change ((s.mem.write64 (s.readReg64 .x2) (s.readReg64 (.gpr 5))).write64
    (s.readReg64 .x2 + 8#64) (s.readReg64 .x3)).cells address = _
  rw [write_word_frame _ (s.readReg64 .x2) address 8 _ (by decide) apart]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    write_word_frame s.mem (s.readReg64 .x2) address 0 (s.readReg64 (.gpr 5)) (by decide) apart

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
