import Models.ObservedARM64
import Proofs.VarintPutARM64Concurrency
import Reference.Observed

namespace Libp2p.Observed.ARM64

open Arm64

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin image.length) :
    (program base).fetchMem memory (base + offset i) =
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

private theorem write8_canWrite (m : Memory) (a q : BitVec 64) (v : BitVec 8) (n : Nat) :
    (m.write8 a v).canWrite q n = m.canWrite q n := by
  exact Libp2p.VarintPut.ARM64.write8_allPerm m a q v _ n

private theorem write32_canWrite (m : Memory) (a q : BitVec 64) (v : BitVec 32) (n : Nat) :
    (m.write32 a v).canWrite q n = m.canWrite q n := by
  simp only [Memory.write32, write8_canWrite]

private theorem write64_canWrite (m : Memory) (a q : BitVec 64) (v : BitVec 64) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp only [Memory.write64, write8_canWrite]

theorem eval_load (base : BitVec 64) (s : State) (target : Reg) (selector : Bool) (off : BitVec 64)
    (readable : s.mem.canRead (s.readReg64 (if selector then .x1 else .x0) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset (if selector then .x1 else .x0) off)) s =
      (s.writeReg64 target (s.mem.read64 (s.readReg64 (if selector then .x1 else .x0) + off))).advancePC := by
  cases selector <;>
    first
    | change (if !s.mem.canRead (s.readReg64 .x0 + off) 8 then _ else _) = _
      rw [show s.mem.canRead (s.readReg64 .x0 + off) 8 = true from readable]
      rfl
    | change (if !s.mem.canRead (s.readReg64 .x1 + off) 8 then _ else _) = _
      rw [show s.mem.canRead (s.readReg64 .x1 + off) 8 = true from readable]
      rfl

theorem eval_load_pair (base : BitVec 64) (s : State) (first second : Reg)
    (off : BitVec 64)
    (readFirst : s.mem.canRead (s.readReg64 .x0 + off) 8 = true)
    (readSecond : s.mem.canRead (s.readReg64 .x0 + off + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false first second (.Offset .x0 off)) s =
      ((s.writeReg64 first (s.mem.read64 (s.readReg64 .x0 + off))).writeReg64 second
        (s.mem.read64 (s.readReg64 .x0 + off + 8))).advancePC := by
  change (if !(s.mem.canRead (s.readReg64 .x0 + off) 8 &&
      s.mem.canRead (s.readReg64 .x0 + off + 8) 8) then _ else _) = _
  rw [readFirst, readSecond]
  rfl

theorem eval_store_word (base : BitVec 64) (s : State) (source : Reg) (off : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 .x0 + off) 8 = true) :
    (program base).evalInst (.str .X64 source (.Offset .x0 off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x0 + off) (s.readReg64 source))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x0 + off) 8 then _ else _) = _
  rw [writable]
  rfl

theorem eval_store_byte (base : BitVec 64) (s : State) (source : Reg)
    (writable : s.mem.canWrite (s.readReg64 .x2) 1 = true) :
    (program base).evalInst (.str .B8 source (.PostIndex .x2 1)) s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x2)
        ((s.readReg64 source).truncate 8))).writeReg64 .x2 (s.readReg64 .x2 + 1)).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x2) 1 then _ else _) = _
  rw [writable]
  rfl

theorem eval_store_ipv4 (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x2) 4 = true) :
    (program base).evalInst (.str .W32 .x8 (.PostIndex .x2 4)) s =
      ((s.setMem (s.mem.write32 (s.readReg64 .x2)
        ((s.readReg64 .x8).truncate 32))).writeReg64 .x2 (s.readReg64 .x2 + 4)).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x2) 4 then _ else _) = _
  rw [writable]
  rfl

theorem eval_zero_output (base : BitVec 64) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x0 + 8) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x0 + 8 + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x0 8)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x0 + 8) 0).write64
        (s.readReg64 .x0 + 8 + 8#64) 0)).advancePC := by
  change (if !(s.mem.canWrite _ 8 && s.mem.canWrite _ 8) then _ else _) = _
  dsimp only
  rw [first, second]
  rfl

theorem eval_store_ipv6 (base : BitVec 64) (s : State)
    (writeFirst : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true) :
    (program base).evalInst (.stp .W64 .x8 .x9 (.PostIndex .x2 16)) s =
      ((s.setMem ((s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x8)).write64
        (s.readReg64 .x2 + 8) (s.readReg64 .x9))).writeReg64 .x2
        (s.readReg64 .x2 + 16)).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 .x2) 8 &&
    s.mem.canWrite (s.readReg64 .x2 + 8) 8) then _ else _) = _
  rw [writeFirst, writeSecond]
  rfl

private theorem eval_load_x0 (base : BitVec 64) (s : State) (target : Reg) (off : BitVec 64)
    (h : s.mem.canRead (s.readReg64 .x0 + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset .x0 off)) s =
      (s.writeReg64 target (s.mem.read64 (s.readReg64 .x0 + off))).advancePC :=
  eval_load base s target false off h

private theorem eval_load_x1 (base : BitVec 64) (s : State) (target : Reg) (off : BitVec 64)
    (h : s.mem.canRead (s.readReg64 .x1 + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset .x1 off)) s =
      (s.writeReg64 target (s.mem.read64 (s.readReg64 .x1 + off))).advancePC :=
  eval_load base s target true off h

private theorem eval_move_output (base : BitVec 64) (s : State) :
    (program base).evalInst (.logicalShift .W64 .ORR .x0 .xzr .x2 .LSL 0) s =
      (s.writeReg64 .x0 (s.readReg64 .x2)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, State.readReg, State.writeReg,
    State.readReg64, shiftVal, shift64, evalLogical]

private theorem eval_advance (base : BitVec 64) (s : State) (rd rn : Reg) (off : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD rd rn off false) s =
      (s.writeReg64 rd (s.readReg64 rn + off.zeroExtend 64)).advancePC := by
  change (s.writeReg64 rd (AddWithCarry64 (s.readReg64 rn) (off.zeroExtend 64) false).1).advancePC = _
  congr 2
  change (0#65 + ((off.zeroExtend 64).setWidth 65 +
    (s.readReg64 rn).setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  exact BitVec.add_comm _ _

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem eval_difference (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB .x2 .x2 .x0 .LSL 0) s =
      (s.writeReg64 .x2 (s.readReg64 .x2 - s.readReg64 .x0)).advancePC := by
  change (s.writeReg64 .x2 (AddWithCarry64 (s.readReg64 .x2)
    (~~~(s.readReg64 .x0 <<< (0 : Nat))) true).1).advancePC = _
  rw [BitVec.shiftLeft_zero, subtract]

private theorem eval_sub_eight (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUB .x2 .x2 8 false) s =
      (s.writeReg64 .x2 (s.readReg64 .x2 - 8#64)).advancePC := by
  change (s.writeReg64 .x2 (AddWithCarry64 (s.readReg64 .x2) (~~~(8#64)) true).1).advancePC = _
  rw [subtract]

private theorem eval_compare (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x3 6 false) s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x3) (~~~(6#64)) true).2).advancePC := rfl

private theorem eq_flag (a : BitVec 64) :
    (AddWithCarry64 a (~~~(6#64)) true).2.z = (a == 6) := by
  change ((AddWithCarry64 a (~~~(6#64)) true).1 == 0) = _
  rw [subtract]
  bv_decide

private theorem eval_branch_family (base : BitVec 64) (s : State) :
    (program base).evalInst (.bCond .EQ 20) s =
      if s.pstate.z then s.setPC (s.pc + 20) else s.advancePC := rfl

theorem eval_cbz (base : BitVec 64) (s : State) (nonzero : Bool) (off : BitVec 64) :
    (program base).evalInst (.cbz .W64 nonzero .x6 off) s =
      if ((s.readReg64 .x6 == 0) != nonzero) then s.setPC (s.pc + off) else s.advancePC := by
  cases nonzero <;> simp [Program.evalInst, execInstWithSvc, State.readReg]

private theorem eval_literal32 (base : BitVec 64) (s : State) (v : BitVec 16) :
    (program base).evalInst (.moveWide .W32 .MOVZ .x4 v 0) s =
      (s.writeReg64 .x4 (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]

private theorem eval_zero_status (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := by rfl

private theorem eval_branch (base : BitVec 64) (s : State) (off : BitVec 64) :
    (program base).evalInst (.b off) s = s.setPC (s.pc + off) := by rfl

private theorem eval_shift_port (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x5 .x7 8 63) s =
      (s.writeReg64 .x5 (s.readReg64 .x7 >>> 8)).advancePC := by rfl

private theorem eval_return (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by rfl

def Readable (s : State) : Prop :=
  s.mem.canRead (s.readReg64 .x1) 8 = true ∧
  ∀ n : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * n.val)) 8 = true

def Writable (s : State) : Prop :=
  ∀ offset width : Nat, offset + width ≤ 32 →
    s.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 offset) width = true

def run (base : BitVec 64) (sites : List Nat) (s : State) : State :=
  sites.foldl (fun state site => (program base).evalInst instructions[site]! state) s

def zeroField (m : Memory) (out : BitVec 64) : Memory :=
  ((m.write64 (out + 8) 0).write64 (out + 16) 0).write64 (out + 24) 0

@[local simp] private theorem advancePC_pc (s : State) :
    (s.advancePC).pc = s.pc + 4 := rfl

@[local simp] private theorem setPC_pc (s : State) (pc : BitVec 64) :
    (s.setPC pc).pc = pc := rfl

@[local simp] private theorem setMem_pc (s : State) (m : Memory) :
    (s.setMem m).pc = s.pc := rfl

@[local simp] private theorem setPState_pc (s : State) (ps : PState) :
    (s.setPState ps).pc = s.pc := rfl

@[local simp] private theorem writeReg64_pc (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pc = s.pc := rfl

@[local simp] private theorem advancePC_mem (s : State) :
    (s.advancePC).mem = s.mem := rfl

@[local simp] private theorem setPC_mem (s : State) (pc : BitVec 64) :
    (s.setPC pc).mem = s.mem := rfl

@[local simp] private theorem setMem_mem (s : State) (m : Memory) :
    (s.setMem m).mem = m := rfl

@[local simp] private theorem setPState_mem (s : State) (ps : PState) :
    (s.setPState ps).mem = s.mem := rfl

@[local simp] private theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl

@[local simp] private theorem advancePC_status (s : State) :
    (s.advancePC).status = s.status := rfl

@[local simp] private theorem setPC_status (s : State) (pc : BitVec 64) :
    (s.setPC pc).status = s.status := rfl

@[local simp] private theorem setMem_status (s : State) (m : Memory) :
    (s.setMem m).status = s.status := rfl

@[local simp] private theorem setPState_status (s : State) (ps : PState) :
    (s.setPState ps).status = s.status := rfl

@[local simp] private theorem writeReg64_status (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).status = s.status := rfl

@[local simp] private theorem advancePC_pstate (s : State) :
    (s.advancePC).pstate = s.pstate := rfl

@[local simp] private theorem setPC_pstate (s : State) (pc : BitVec 64) :
    (s.setPC pc).pstate = s.pstate := rfl

@[local simp] private theorem setMem_pstate (s : State) (m : Memory) :
    (s.setMem m).pstate = s.pstate := rfl

@[local simp] private theorem setPState_pstate (s : State) (ps : PState) :
    (s.setPState ps).pstate = ps := rfl

@[local simp] private theorem writeReg64_pstate (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pstate = s.pstate := rfl

@[local simp] private theorem advancePC_sp (s : State) :
    (s.advancePC).sp = s.sp := rfl

@[local simp] private theorem setPC_sp (s : State) (pc : BitVec 64) :
    (s.setPC pc).sp = s.sp := rfl

@[local simp] private theorem setMem_sp (s : State) (m : Memory) :
    (s.setMem m).sp = s.sp := rfl

@[local simp] private theorem setPState_sp (s : State) (ps : PState) :
    (s.setPState ps).sp = s.sp := rfl

@[local simp] private theorem writeReg64_sp (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).sp = if r = .sp then v else s.sp := by cases r <;> rfl

@[local simp] private theorem advancePC_read (s : State) (r : Reg) :
    (s.advancePC).readReg64 r = s.readReg64 r := by cases r <;> rfl

@[local simp] private theorem setPC_read (s : State) (pc : BitVec 64) (r : Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := by cases r <;> rfl

@[local simp] private theorem setMem_read (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl

@[local simp] private theorem setPState_read (s : State) (ps : PState) (r : Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := by cases r <;> rfl

@[local simp] private theorem read_gpr_write_gpr (s : State) (i j : BitVec 5)
    (v : BitVec 64) : (s.writeReg64 (.gpr i) v).readReg64 (.gpr j) =
      if j = 31#5 then 0 else if i = j then v else s.readReg64 (.gpr j) := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 31#5 <;>
      simp [State.writeReg64, State.readReg64, RegFile.read, RegFile.write, hi]
  · by_cases hi : i = 31#5 <;> by_cases hj : j = 31#5 <;>
      simp [State.writeReg64, State.readReg64, RegFile.read, RegFile.write, hi, hj, hij, Ne.symm hij] <;> exact fun h => False.elim (hij (hi.trans h))

@[local simp] private theorem read_zero (s : State) : s.readReg64 .xzr = 0 := rfl

set_option linter.unusedSimpArgs false in
private theorem start (base : BitVec 64) (s : State) (read : Readable s) (write : Writable s) :
    run base (List.range 8) s =
      let family := s.mem.read64 (s.readReg64 .x0)
      let port := s.mem.read64 (s.readReg64 .x0 + 8)
      let ipLo := s.mem.read64 (s.readReg64 .x0 + 16)
      let ipHi := s.mem.read64 (s.readReg64 .x0 + 24)
      let quic := s.mem.read64 (s.readReg64 .x1)
      let out := s.readReg64 .x2
      s.writeReg64 .x6 quic |>.writeReg64 .x3 family |>.writeReg64 .x7 port
        |>.writeReg64 .x8 ipLo |>.writeReg64 .x9 ipHi |>.writeReg64 .x0 out
        |>.setMem (zeroField s.mem out) |>.writeReg64 .x2 (out + 8)
        |>.setPC (s.pc + 32) := by
  have rq := read.1
  have r0 := read.2 0
  have r1 := read.2 1
  have r2 := read.2 2
  have r3 := read.2 3
  have w8 := write 8 8 (by decide)
  have w16 := write 16 8 (by decide)
  have w24 := write 24 8 (by decide)
  change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at r0
  simp only [BitVec.add_zero] at r0
  change s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true at r1
  change s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true at r2
  change s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true at r3
  change s.mem.canWrite (s.readReg64 .x2 + 8#64) 8 = true at w8
  change s.mem.canWrite (s.readReg64 .x2 + 16#64) 8 = true at w16
  change s.mem.canWrite (s.readReg64 .x2 + 24#64) 8 = true at w24
  simp only [run, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
    List.foldl_cons, List.foldl_nil]
  simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp only [Reg.x0, Reg.x1, Reg.x2] at rq r0 r1 r2 r3 w8 w16 w24
  simp (disch := simp [Reg.x0, Reg.x1, Reg.x2, rq, r0, r1, r2, r3, BitVec.add_assoc])
    only [eval_load_x0, eval_load_x1, eval_load_pair, eval_move_output]
  rw [eval_zero_output]
  · rw [eval_store_word]
    · simp [eval_advance, zeroField, BitVec.add_assoc]
      simp [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    · simpa [Reg.x0, Reg.x2, write64_canWrite] using w24
  · simpa [Reg.x0, Reg.x2] using w8
  · simpa [Reg.x0, Reg.x2, BitVec.add_assoc] using w16

@[local simp] private theorem overwrite_register (r : RegFile) (i : BitVec 5) (x y : BitVec 64) :
    (r.write i x).write i y = r.write i y := by
  cases r
  simp only [RegFile.write, RegFile.mk.injEq]
  funext j
  by_cases h : j = i <;> simp [h]

private def ipv4Sites : List Nat := [8, 9, 10, 11, 12, 13]
private def ipv6Sites : List Nat := [8, 9, 14, 15, 16]

private def ipMem (ipv6 : Bool) (s : State) : Memory :=
  let dst := s.readReg64 .x2
  if ipv6 then
    ((s.mem.write8 dst 41).write64 (dst + 1) (s.readReg64 .x8)).write64 (dst + 9)
      (s.readReg64 .x9)
  else
    (s.mem.write8 dst 4).write32 (dst + 1) ((s.readReg64 .x8).truncate 32)

private theorem ip4_effect (base : BitVec 64) (s : State)
    (family : s.readReg64 .x3 ≠ 6)
    (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (writeIP : s.mem.canWrite (s.readReg64 .x2 + 1) 4 = true) :
    let final := run base ipv4Sites s
    final = (s.setPState (AddWithCarry64 (s.readReg64 .x3) (~~~(6#64)) true).2
      |>.writeReg64 .x4 4 |>.writeReg64 .x2 (s.readReg64 .x2 + 5)
      |>.setMem (ipMem false s) |>.setPC (s.pc + 36)) := by
  simp only [run, ipv4Sites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ]
  have nz : (s.readReg64 .x3 == 6) = false := by simpa using family
  rw [eval_compare, eval_branch_family]
  simp only [advancePC_pstate, setPState_pstate, eq_flag, nz, Bool.false_eq_true, if_false,
    eval_literal32, eval_branch]
  rw [eval_store_byte, eval_store_ipv4]
  · simp [ipMem, BitVec.add_assoc]
    simp [State.advancePC, State.setPC, State.writeReg64, State.setMem, State.setPState,
      BitVec.add_assoc]
  · simpa [Reg.x2, write8_canWrite] using writeIP
  · simpa [Reg.x2] using tag

private theorem ip6_effect (base : BitVec 64) (s : State)
    (family : s.readReg64 .x3 = 6)
    (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x2 + 1) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x2 + 9) 8 = true) :
    let final := run base ipv6Sites s
    final = (s.setPState (AddWithCarry64 (s.readReg64 .x3) (~~~(6#64)) true).2
      |>.writeReg64 .x4 41 |>.writeReg64 .x2 (s.readReg64 .x2 + 17)
      |>.setMem (ipMem true s) |>.setPC (s.pc + 36)) := by
  simp only [run, ipv6Sites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ]
  have equal : (s.readReg64 .x3 == 6) = true := by simpa using family
  rw [eval_compare, eval_branch_family]
  simp only [advancePC_pstate, setPState_pstate, eq_flag, equal, if_true, eval_literal32]
  rw [eval_store_byte, eval_store_ipv6]
  · simp [ipMem, BitVec.add_assoc]
    simp [State.advancePC, State.setPC, State.writeReg64, State.setMem, State.setPState,
      BitVec.add_assoc]
  · simpa [Reg.x2, write8_canWrite] using writeFirst
  · simpa [Reg.x2, write8_canWrite, BitVec.add_assoc] using writeSecond
  · simpa [Reg.x2] using tag

private def tcpSites : List Nat := [17, 18, 19, 20]
private def udpSites : List Nat := [17, 21, 22, 23, 24]
private def portSites : List Nat := [25, 26, 27]
private def endTcpSites : List Nat := [28]
private def endQuicSites : List Nat := [28, 29, 30, 31, 32]
private def returnSites : List Nat := [33, 34, 35, 36, 37]

private theorem tcp_effect (base : BitVec 64) (s : State)
    (tcp : s.readReg64 .x6 = 0) (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true) :
    run base tcpSites s = (s.writeReg64 .x4 6 |>.writeReg64 .x2 (s.readReg64 .x2 + 1)
      |>.setMem (s.mem.write8 (s.readReg64 .x2) 6) |>.setPC (s.pc + 32)) := by
  have selector : (s.readReg64 .x6 == 0) = true := by simpa using tcp
  simp only [run, tcpSites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ, eval_cbz, selector, show (true != true) = false from rfl,
    Bool.false_eq_true, if_false, eval_literal32, eval_branch]
  rw [eval_store_byte]
  · simp [State.advancePC, State.setPC, State.writeReg64, State.setMem,
      BitVec.add_assoc, State.readReg64, RegFile.write, RegFile.read]
  · simpa [Reg.x2] using tag

private theorem udp_effect (base : BitVec 64) (s : State)
    (quic : s.readReg64 .x6 ≠ 0) (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (next : s.mem.canWrite (s.readReg64 .x2 + 1) 1 = true) :
    run base udpSites s = (s.writeReg64 .x4 145 |>.writeReg64 .x2 (s.readReg64 .x2 + 1)
      |>.writeReg64 .x4 2 |>.writeReg64 .x2 (s.readReg64 .x2 + 2)
      |>.setMem ((s.mem.write8 (s.readReg64 .x2) 145).write8 (s.readReg64 .x2 + 1) 2)
      |>.setPC (s.pc + 32)) := by
  have selector : (s.readReg64 .x6 == 0) = false := by simpa using quic
  simp only [run, udpSites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ, eval_cbz, selector, show (false != true) = true from rfl,
    if_true, eval_literal32]
  rw (occs := .pos [2]) [eval_store_byte]
  · rw [eval_store_byte]
    · simp [BitVec.add_assoc]
      simp [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    · simpa [Reg.x2, write8_canWrite] using next
  · simpa [Reg.x2] using tag

private theorem port_effect (base : BitVec 64) (s : State)
    (hi : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (lo : s.mem.canWrite (s.readReg64 .x2 + 1) 1 = true) :
    let port := s.readReg64 .x7
    let hiByte := ((port >>> 8)).truncate 8
    let loByte := port.truncate 8
    run base portSites s = (s.writeReg64 .x5 (port >>> 8)
      |>.writeReg64 .x2 (s.readReg64 .x2 + 2)
      |>.setMem ((s.mem.write8 (s.readReg64 .x2) hiByte).write8 (s.readReg64 .x2 + 1) loByte)
      |>.setPC (s.pc + 12)) := by
  simp only [run, portSites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ, eval_shift_port]
  rw [eval_store_byte _ _ .x5, eval_store_byte _ _ .x7]
  · simp [BitVec.add_assoc]
    simp [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
  · simpa [Reg.x2, write8_canWrite] using lo
  · simpa [Reg.x2] using hi

private theorem end_tcp_effect (base : BitVec 64) (s : State) (tcp : s.readReg64 .x6 = 0) :
    run base endTcpSites s = s.setPC (s.pc + 20) := by
  have selector : (s.readReg64 .x6 == 0) = true := by simpa using tcp
  simp only [run, endTcpSites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ, eval_cbz, selector, show (true != false) = true from rfl,
    if_true]

private theorem end_quic_effect (base : BitVec 64) (s : State)
    (quic : s.readReg64 .x6 ≠ 0) (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (next : s.mem.canWrite (s.readReg64 .x2 + 1) 1 = true) :
    run base endQuicSites s = (s.writeReg64 .x4 205 |>.writeReg64 .x2 (s.readReg64 .x2 + 1)
      |>.writeReg64 .x4 3 |>.writeReg64 .x2 (s.readReg64 .x2 + 2)
      |>.setMem ((s.mem.write8 (s.readReg64 .x2) 205).write8 (s.readReg64 .x2 + 1) 3)
      |>.setPC (s.pc + 20)) := by
  have selector : (s.readReg64 .x6 == 0) = false := by simpa using quic
  simp only [run, endQuicSites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ, eval_cbz, selector, show (false != false) = false from rfl,
    Bool.false_eq_true, if_false, eval_literal32]
  rw (occs := .pos [2]) [eval_store_byte]
  · rw [eval_store_byte]
    · simp [BitVec.add_assoc]
      simp [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    · simpa [Reg.x2, write8_canWrite] using next
  · simpa [Reg.x2] using tag

private theorem return_effect (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x0) 8 = true) :
    let length := s.readReg64 .x2 - s.readReg64 .x0 - 8
    run base returnSites s = (s.writeReg64 .x2 length |>.writeReg64 .x0 0
      |>.setMem (s.mem.write64 (s.readReg64 .x0) length) |>.setPC (s.readReg64 .lr)) := by
  simp only [run, returnSites, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem!_cons_zero, List.getElem!_cons_succ, eval_difference, eval_sub_eight,
    eval_zero_status, eval_return]
  rw [eval_store_word]
  · simp
    simp [State.advancePC, State.setPC, State.writeReg64, State.setMem]
  · simpa [Reg.x0] using grant

private theorem run_append (base : BitVec 64) (left right : List Nat) (s : State) :
    run base (left ++ right) s = run base right (run base left s) := by
  simp [run, List.foldl_append]

private theorem path_segments (ipv6 quic : Bool) :
    path ipv6 quic = List.range 8 ++ (if ipv6 then ipv6Sites else ipv4Sites) ++
      (if quic then udpSites else tcpSites) ++ portSites ++
      (if quic then endQuicSites else endTcpSites) ++ returnSites := by
  cases ipv6 <;> cases quic <;> rfl

def ipv6 (s : State) : Bool := s.mem.read64 (s.readReg64 .x0) == 6
def quic (s : State) : Bool := s.mem.read64 (s.readReg64 .x1) != 0

def expectedMem (s : State) : Memory :=
  let out := s.readReg64 .x2
  let m := zeroField s.mem out
  let ipLo := s.mem.read64 (s.readReg64 .x0 + 16)
  let ipHi := s.mem.read64 (s.readReg64 .x0 + 24)
  let m := if ipv6 s then
    ((m.write8 (out + 8) 41).write64 (out + 9) ipLo).write64 (out + 17) ipHi
  else
    (m.write8 (out + 8) 4).write32 (out + 9) (ipLo.truncate 32)
  let tag := out + (if ipv6 s then 25 else 13)
  let m := if quic s then (m.write8 tag 145).write8 (tag + 1) 2 else m.write8 tag 6
  let port := s.mem.read64 (s.readReg64 .x0 + 8)
  let dst := tag + (if quic s then 2 else 1)
  let m := (m.write8 dst ((port >>> 8).truncate 8)).write8 (dst + 1) (port.truncate 8)
  let m := if quic s then (m.write8 (dst + 2) 205).write8 (dst + 3) 3 else m
  m.write64 out ((if ipv6 s then 17 else 5) + (if quic s then 6 else 3))

private theorem remove_base (p n : BitVec 64) : p + n - p - 8#64 = n - 8#64 := by
  rw [BitVec.add_comm p n, BitVec.add_sub_cancel]

private theorem writeReg64_read_other (s : State) (r q : Reg) (v : BitVec 64) (apart : r ≠ q) :
    (s.writeReg64 r v).readReg64 q = s.readReg64 q := by
  cases r <;> cases q <;> simp_all [State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  case gpr.gpr a b =>
    by_cases ha : a = 31#5 <;> by_cases hb : b = 31#5 <;> simp [ha, hb, Ne.symm apart]

private theorem setMem_readReg64 (s : State) (m : Memory) (q : Reg) :
    (s.setMem m).readReg64 q = s.readReg64 q := by
  cases q <;> rfl

private theorem setPState_readReg64 (s : State) (p : PState) (q : Reg) :
    (s.setPState p).readReg64 q = s.readReg64 q := by
  cases q <;> rfl

private theorem advancePC_readReg64 (s : State) (q : Reg) :
    s.advancePC.readReg64 q = s.readReg64 q := by
  cases q <;> rfl

private theorem setPC_readReg64 (s : State) (pc : BitVec 64) (q : Reg) :
    (s.setPC pc).readReg64 q = s.readReg64 q := by
  cases q <;> rfl

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, pstate := PState.zero, mem := Memory.empty }

def clobbered : List Reg := [.x0, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem replay_effect (base : BitVec 64) (s : State) (read : Readable s) (write : Writable s) :
    let final := run base (path (ipv6 s) (quic s)) s
    final.mem = expectedMem s ∧ final.pc = s.readReg64 .lr ∧ final.readReg64 .x0 = 0 ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    (∀ r, r ∉ clobbered → final.readReg64 r = s.readReg64 r) ∧
    ambient final = ambient s := by
  have w0 := write 0 8 (by decide)
  have w8 := write 8 1 (by decide)
  have w9a := write 9 4 (by decide)
  have w9b := write 9 8 (by decide)
  have w13 := write 13 1 (by decide)
  have w14 := write 14 1 (by decide)
  have w15 := write 15 1 (by decide)
  have w16 := write 16 1 (by decide)
  have w17a := write 17 1 (by decide)
  have w17b := write 17 8 (by decide)
  have w18 := write 18 1 (by decide)
  have w25 := write 25 1 (by decide)
  have w26 := write 26 1 (by decide)
  have w27 := write 27 1 (by decide)
  have w28 := write 28 1 (by decide)
  have w29 := write 29 1 (by decide)
  have w30 := write 30 1 (by decide)
  have w0' : s.mem.canWrite (s.readReg64 .x2) 8 = true := by simpa using w0
  simp only [path_segments, run_append, start base s read write]
  by_cases ipv6Test : ipv6 s <;> by_cases quicTest : quic s
  all_goals simp only [ipv6Test, quicTest, if_true, if_false, Bool.false_eq_true, not_false_eq_true]
  all_goals first | rw [ip6_effect] | rw [ip4_effect]
  all_goals try first | rw [tcp_effect] | rw [udp_effect]
  all_goals try rw [port_effect]
  all_goals try first | rw [end_tcp_effect] | rw [end_quic_effect]
  all_goals try rw [return_effect]
  all_goals simp [ipv6, quic, expectedMem, ipMem, zeroField, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
    Reg.x6, Reg.x7, Reg.x8, Reg.x9, write8_canWrite, write32_canWrite, write64_canWrite,
    BitVec.add_assoc, remove_base, ipv6Test, quicTest] at *
  all_goals simp_all [remove_base]
  all_goals
    constructor
    · intro r preserved
      have apart (q : Reg) (hq : q ∈ clobbered) : q ≠ r := by
        intro eq
        subst q
        exact preserved hq
      simp (config := {failIfUnchanged := false}) only [setPC_readReg64, setMem_readReg64, setPState_readReg64, advancePC_readReg64,
        writeReg64_read_other _ .x4 r _ (apart .x4 (by simp [clobbered])),
        writeReg64_read_other _ .x5 r _ (apart .x5 (by simp [clobbered])),
        writeReg64_read_other _ (.gpr 0#5) r _ (apart .x0 (by simp [clobbered])),
        writeReg64_read_other _ (.gpr 2#5) r _ (apart .x2 (by simp [clobbered])),
        writeReg64_read_other _ (.gpr 3#5) r _ (apart .x3 (by simp [clobbered])),
        writeReg64_read_other _ (.gpr 6#5) r _ (apart .x6 (by simp [clobbered])),
        writeReg64_read_other _ (.gpr 7#5) r _ (apart .x7 (by simp [clobbered])),
        writeReg64_read_other _ (.gpr 8#5) r _ (apart .x8 (by simp [clobbered])),
        writeReg64_read_other _ (.gpr 9#5) r _ (apart .x9 (by simp [clobbered]))]
    · rfl

private theorem read_store_byte (m : Memory) (p q : BitVec 64) (v : BitVec 8) :
    (m.write8 p v).read8 q = if q = p then v else m.read8 q := by
  by_cases h : q = p <;> simp [Memory.write8, Memory.read8, h]

private theorem addressEq (p a b : BitVec 64) : p + a = p + b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (fun v => v - p) h
    change p + a - p = p + b - p at h'
    rwa [BitVec.add_comm p a, BitVec.add_sub_cancel,
      BitVec.add_comm p b, BitVec.add_sub_cancel] at h' 
  · exact congrArg (p + ·)

def entryIP (s : State) : List UInt8 :=
  (s.mem.readBytes (s.readReg64 .x0 + 16) (ipWidth (ipv6 s))).map UInt8.ofBitVec

def entryPort (s : State) : UInt16 :=
  UInt16.ofBitVec ((s.mem.read64 (s.readReg64 .x0 + 8)).truncate 16)

private theorem read_bytes_length (m : Memory) (a : BitVec 64) (n : Nat) :
    (m.readBytes a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [Memory.readBytes, ih]

theorem entryIP_width (s : State) : (entryIP s).length = ipWidth (ipv6 s) := by
  simp [entryIP, read_bytes_length]

def referenceOutput (s : State) : List Nat :=
  let bytes := Multiformats.Multiaddr.toBytes
    (address (ipv6 s) (quic s) (entryIP s) (entryPort s) (entryIP_width s))
  bytes.length :: (List.replicate 7 0 ++ bytes ++ List.replicate (24 - bytes.length) 0)

private theorem port_hi_matches (p : BitVec 64) :
    ((p >>> 8).truncate 8).toNat = ((UInt16.ofBitVec (p.truncate 16) >>> 8).toUInt8).toNat := by
  apply congrArg BitVec.toNat
  change (p >>> 8).setWidth 8 = ((p.setWidth 16) >>> 8).setWidth 8
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  rw [BitVec.extractLsb'_setWidth_of_le (by decide : 8 + 8 ≤ 16)]

private theorem port_lo_matches (p : BitVec 64) :
    (p.truncate 8).toNat = (UInt16.ofBitVec (p.truncate 16)).toUInt8.toNat := by
  apply congrArg BitVec.toNat
  change p.truncate 8 = (p.truncate 16).truncate 8
  bv_decide

private theorem read64_byte0 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 0 8) = m.read8 (p + 0#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read64_byte1 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 8 8) = m.read8 (p + 1#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read64_byte2 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 16 8) = m.read8 (p + 2#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read64_byte3 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 24 8) = m.read8 (p + 3#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read64_byte4 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 32 8) = m.read8 (p + 4#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read64_byte5 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 40 8) = m.read8 (p + 5#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read64_byte6 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 48 8) = m.read8 (p + 6#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read64_byte7 (m : Memory) (p : BitVec 64) :
    ((m.read64 p).extractLsb' 56 8) = m.read8 (p + 7#64) := by
  simp only [Memory.read64]
  bv_decide

private theorem read32_byte0 (m : Memory) (p : BitVec 64) :
    (((m.read64 p).truncate 32).extractLsb' 0 8) = m.read8 (p + 0#64) := by
  rw [BitVec.extractLsb'_setWidth_of_le (by decide : 0 + 8 ≤ 32)]
  exact read64_byte0 m p

private theorem read32_byte1 (m : Memory) (p : BitVec 64) :
    (((m.read64 p).truncate 32).extractLsb' 8 8) = m.read8 (p + 1#64) := by
  rw [BitVec.extractLsb'_setWidth_of_le (by decide : 8 + 8 ≤ 32)]
  exact read64_byte1 m p

private theorem read32_byte2 (m : Memory) (p : BitVec 64) :
    (((m.read64 p).truncate 32).extractLsb' 16 8) = m.read8 (p + 2#64) := by
  rw [BitVec.extractLsb'_setWidth_of_le (by decide : 16 + 8 ≤ 32)]
  exact read64_byte2 m p

private theorem read32_byte3 (m : Memory) (p : BitVec 64) :
    (((m.read64 p).truncate 32).extractLsb' 24 8) = m.read8 (p + 3#64) := by
  rw [BitVec.extractLsb'_setWidth_of_le (by decide : 24 + 8 ≤ 32)]
  exact read64_byte3 m p

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2000 in
set_option linter.unusedSimpArgs false in
theorem expected_bytes (s : State) :
    ((expectedMem s).readBytes (s.readReg64 .x2) 32).map BitVec.toNat =
      referenceOutput s := by
  unfold referenceOutput
  rw [← wire_eq_toBytes]
  by_cases ipv6Test : ipv6 s <;> by_cases quicTest : quic s
  all_goals
    simp [expectedMem, zeroField, entryIP, entryPort, ipWidth, portBytes, wire,
      ipv6Test, quicTest, Bool.false_eq_true, Memory.readBytes, Memory.write64, Memory.write32,
      read_store_byte, BitVec.add_assoc, addressEq, port_hi_matches, port_lo_matches,
      read64_byte0, read64_byte1, read64_byte2, read64_byte3,
      read64_byte4, read64_byte5, read64_byte6, read64_byte7,
      read32_byte0, read32_byte1, read32_byte2, read32_byte3]
  all_goals exact port_hi_matches (s.mem.read64 (s.readReg64 .x0 + 8))

private theorem outside_write8 (m : Memory) (out a : BitVec 64) (off : Nat) (v : BitVec 8)
    (within : off < 32) (apart : ∀ i < 32, a ≠ out + BitVec.ofNat 64 i) :
    (m.write8 (out + BitVec.ofNat 64 off) v).cells a = m.cells a := by
  simp [Memory.write8, apart off within]

private theorem outside_write32 (m : Memory) (out a : BitVec 64) (off : Nat) (v : BitVec 32)
    (within : off + 4 ≤ 32) (apart : ∀ i < 32, a ≠ out + BitVec.ofNat 64 i) :
    (m.write32 (out + BitVec.ofNat 64 off) v).cells a = m.cells a := by
  have frame (i : Nat) (hi : i < 4) (m : Memory) (b : BitVec 8) :
      (m.write8 (out + (BitVec.ofNat 64 off + BitVec.ofNat 64 i)) b).cells a = m.cells a := by
    rw [← BitVec.ofNat_add]
    exact outside_write8 m out a (off + i) b (by omega) apart
  simp only [Memory.write32, BitVec.add_assoc,
    frame 3 (by decide), frame 2 (by decide), frame 1 (by decide), frame 0 (by decide)]

private theorem outside_write64 (m : Memory) (out a : BitVec 64) (off : Nat) (v : BitVec 64)
    (within : off + 8 ≤ 32) (apart : ∀ i < 32, a ≠ out + BitVec.ofNat 64 i) :
    (m.write64 (out + BitVec.ofNat 64 off) v).cells a = m.cells a := by
  have frame (i : Nat) (hi : i < 8) (m : Memory) (b : BitVec 8) :
      (m.write8 (out + (BitVec.ofNat 64 off + BitVec.ofNat 64 i)) b).cells a = m.cells a := by
    rw [← BitVec.ofNat_add]
    exact outside_write8 m out a (off + i) b (by omega) apart
  simp only [Memory.write64, BitVec.add_assoc,
    frame 7 (by decide), frame 6 (by decide), frame 5 (by decide),
    frame 4 (by decide), frame 3 (by decide), frame 2 (by decide),
    frame 1 (by decide), frame 0 (by decide)]

set_option linter.unusedSimpArgs false in
theorem expected_frame (s : State) (a : BitVec 64)
    (apart : ∀ i < 32, a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i) :
    (expectedMem s).cells a = s.mem.cells a := by
  let out := s.readReg64 .x2
  have frame8 (off : Nat) (within : off < 32) (m : Memory) (v : BitVec 8) :
      (m.write8 (out + BitVec.ofNat 64 off) v).cells a = m.cells a :=
    outside_write8 m out a off v within apart
  have frame64 (off : Nat) (within : off + 8 ≤ 32) (m : Memory) (v : BitVec 64) :
      (m.write64 (out + BitVec.ofNat 64 off) v).cells a = m.cells a :=
    outside_write64 m out a off v within apart
  have word0 (m : Memory) (v : BitVec 64) : (m.write64 out v).cells a = m.cells a := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using frame64 0 (by decide) m v
  have word32 (m : Memory) (v : BitVec 32) : (m.write32 (out + 9) v).cells a = m.cells a :=
    outside_write32 m out a 9 v (by decide) apart
  have b8p (m : Memory) (v : BitVec 8) : (m.write8 (out + 8) v).cells a = m.cells a :=
    frame8 8 (by decide) m v
  have b8e (m : Memory) (v : BitVec 8) : (m.write8 (out + 8#64) v).cells a = m.cells a :=
    frame8 8 (by decide) m v
  have b13p (m : Memory) (v : BitVec 8) : (m.write8 (out + 13) v).cells a = m.cells a :=
    frame8 13 (by decide) m v
  have b13e (m : Memory) (v : BitVec 8) : (m.write8 (out + 13#64) v).cells a = m.cells a :=
    frame8 13 (by decide) m v
  have b14p (m : Memory) (v : BitVec 8) : (m.write8 (out + 14) v).cells a = m.cells a :=
    frame8 14 (by decide) m v
  have b14e (m : Memory) (v : BitVec 8) : (m.write8 (out + 14#64) v).cells a = m.cells a :=
    frame8 14 (by decide) m v
  have b15p (m : Memory) (v : BitVec 8) : (m.write8 (out + 15) v).cells a = m.cells a :=
    frame8 15 (by decide) m v
  have b15e (m : Memory) (v : BitVec 8) : (m.write8 (out + 15#64) v).cells a = m.cells a :=
    frame8 15 (by decide) m v
  have b16p (m : Memory) (v : BitVec 8) : (m.write8 (out + 16) v).cells a = m.cells a :=
    frame8 16 (by decide) m v
  have b16e (m : Memory) (v : BitVec 8) : (m.write8 (out + 16#64) v).cells a = m.cells a :=
    frame8 16 (by decide) m v
  have b17p (m : Memory) (v : BitVec 8) : (m.write8 (out + 17) v).cells a = m.cells a :=
    frame8 17 (by decide) m v
  have b17e (m : Memory) (v : BitVec 8) : (m.write8 (out + 17#64) v).cells a = m.cells a :=
    frame8 17 (by decide) m v
  have b18p (m : Memory) (v : BitVec 8) : (m.write8 (out + 18) v).cells a = m.cells a :=
    frame8 18 (by decide) m v
  have b18e (m : Memory) (v : BitVec 8) : (m.write8 (out + 18#64) v).cells a = m.cells a :=
    frame8 18 (by decide) m v
  have b25p (m : Memory) (v : BitVec 8) : (m.write8 (out + 25) v).cells a = m.cells a :=
    frame8 25 (by decide) m v
  have b25e (m : Memory) (v : BitVec 8) : (m.write8 (out + 25#64) v).cells a = m.cells a :=
    frame8 25 (by decide) m v
  have b26p (m : Memory) (v : BitVec 8) : (m.write8 (out + 26) v).cells a = m.cells a :=
    frame8 26 (by decide) m v
  have b26e (m : Memory) (v : BitVec 8) : (m.write8 (out + 26#64) v).cells a = m.cells a :=
    frame8 26 (by decide) m v
  have b27p (m : Memory) (v : BitVec 8) : (m.write8 (out + 27) v).cells a = m.cells a :=
    frame8 27 (by decide) m v
  have b27e (m : Memory) (v : BitVec 8) : (m.write8 (out + 27#64) v).cells a = m.cells a :=
    frame8 27 (by decide) m v
  have b28p (m : Memory) (v : BitVec 8) : (m.write8 (out + 28) v).cells a = m.cells a :=
    frame8 28 (by decide) m v
  have b28e (m : Memory) (v : BitVec 8) : (m.write8 (out + 28#64) v).cells a = m.cells a :=
    frame8 28 (by decide) m v
  have b29p (m : Memory) (v : BitVec 8) : (m.write8 (out + 29) v).cells a = m.cells a :=
    frame8 29 (by decide) m v
  have b29e (m : Memory) (v : BitVec 8) : (m.write8 (out + 29#64) v).cells a = m.cells a :=
    frame8 29 (by decide) m v
  have b30p (m : Memory) (v : BitVec 8) : (m.write8 (out + 30) v).cells a = m.cells a :=
    frame8 30 (by decide) m v
  have b30e (m : Memory) (v : BitVec 8) : (m.write8 (out + 30#64) v).cells a = m.cells a :=
    frame8 30 (by decide) m v
  have w8 (m : Memory) (v : BitVec 64) : (m.write64 (out + 8) v).cells a = m.cells a :=
    frame64 8 (by decide) m v
  have w9 (m : Memory) (v : BitVec 64) : (m.write64 (out + 9) v).cells a = m.cells a :=
    frame64 9 (by decide) m v
  have w16 (m : Memory) (v : BitVec 64) : (m.write64 (out + 16) v).cells a = m.cells a :=
    frame64 16 (by decide) m v
  have w17 (m : Memory) (v : BitVec 64) : (m.write64 (out + 17) v).cells a = m.cells a :=
    frame64 17 (by decide) m v
  have w24 (m : Memory) (v : BitVec 64) : (m.write64 (out + 24) v).cells a = m.cells a :=
    frame64 24 (by decide) m v
  cases hv : ipv6 s <;> cases hq : quic s <;>
    simp only [expectedMem, zeroField, ← show out = s.readReg64 .x2 from rfl, hv, hq, Bool.false_eq_true,
      if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd, word0, word32,
      b8p, b8e, b13p, b13e, b14p, b14e, b15p, b15e, b16p, b16e, b17p, b17e, b18p, b18e, b25p, b25e, b26p, b26e, b27p, b27e, b28p, b28e, b29p, b29e, b30p, b30e, w8, w9, w16, w17, w24]

def KeepsCode (before after : Memory) : Prop :=
  ∀ q, (before.perm q).x = true → after.cells q = before.cells q

private theorem write_byte_keeps_code (m : Memory) (p : BitVec 64) (b : BitVec 8)
    (write : m.canWrite p 1 = true) : KeepsCode m (m.write8 p b) := by
  intro q exec
  have apart : q ≠ p := by
    intro equal
    subst q
    simp [Memory.canWrite, Memory.allPerm, exec] at write
  simp [Memory.write8, apart]

private theorem keeps_code_trans {a b c : Memory}
    (ab : KeepsCode a b) (bc : KeepsCode b c)
    (perms : ∀ p, b.perm p = a.perm p) : KeepsCode a c := by
  intro q exec
  rw [bc q (by simpa only [perms] using exec), ab q exec]

private theorem byte_permission (m : Memory) (p : BitVec 64) (n i : Nat)
    (permit : m.canWrite p n = true) (hi : i < n) :
    m.canWrite (p + BitVec.ofNat 64 i) 1 = true := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    have h : ((m.perm p).w && !(m.perm p).x) = true ∧ m.canWrite (p + 1) n = true := by
      simpa only [Memory.canWrite, Memory.allPerm, Bool.and_eq_true] using permit
    cases i with
    | zero => simpa [Memory.canWrite, Memory.allPerm] using h.1
    | succ i =>
      simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using
        ih (p + 1) i h.2 (by omega)

private theorem write32_perm (m : Memory) (p q : BitVec 64) (v : BitVec 32) :
    (m.write32 p v).perm q = m.perm q := by
  simp only [Memory.write32, Libp2p.VarintPut.ARM64.write8_perm]

private theorem write64_perm (m : Memory) (p q : BitVec 64) (v : BitVec 64) :
    (m.write64 p v).perm q = m.perm q := by
  simp only [Memory.write64, Libp2p.VarintPut.ARM64.write8_perm]

private theorem write32_keeps_code (m : Memory) (p : BitVec 64) (v : BitVec 32)
    (write : m.canWrite p 4 = true) : KeepsCode m (m.write32 p v) := by
  unfold Memory.write32
  iterate 4 refine keeps_code_trans ?_ (write_byte_keeps_code _ _ _ ?_) ?_
  · intro q _
    rfl
  all_goals try simp only [Libp2p.VarintPut.ARM64.write8_perm, write8_canWrite]
  all_goals first
    | exact fun _ => True.intro
    | exact byte_permission m p 4 0 write (by decide)
    | exact byte_permission m p 4 1 write (by decide)
    | exact byte_permission m p 4 2 write (by decide)
    | exact byte_permission m p 4 3 write (by decide)

private theorem write64_keeps_code (m : Memory) (p : BitVec 64) (v : BitVec 64)
    (write : m.canWrite p 8 = true) : KeepsCode m (m.write64 p v) := by
  unfold Memory.write64
  iterate 8 refine keeps_code_trans ?_ (write_byte_keeps_code _ _ _ ?_) ?_
  · intro q _
    rfl
  all_goals try simp only [Libp2p.VarintPut.ARM64.write8_perm, write8_canWrite]
  all_goals first
    | exact fun _ => True.intro
    | exact byte_permission m p 8 0 write (by decide)
    | exact byte_permission m p 8 1 write (by decide)
    | exact byte_permission m p 8 2 write (by decide)
    | exact byte_permission m p 8 3 write (by decide)
    | exact byte_permission m p 8 4 write (by decide)
    | exact byte_permission m p 8 5 write (by decide)
    | exact byte_permission m p 8 6 write (by decide)
    | exact byte_permission m p 8 7 write (by decide)

private theorem keep_image {base : BitVec 64} {before after : Memory}
    (loaded : HasImage base before)
    (keeps : KeepsCode before after) :
    HasImage base after := by
  intro i
  obtain ⟨align, exec, word⟩ := loaded i
  let p := base + offset i
  change before.canExec p 4 = true at exec
  have execBytes : (before.perm p).x = true ∧ (before.perm (p + 1)).x = true ∧
      (before.perm (p + 2)).x = true ∧ (before.perm (p + 3)).x = true := by
    simpa [Memory.canExec, Memory.allPerm, BitVec.add_assoc] using exec
  obtain ⟨h0, h1, h2, h3⟩ := execBytes
  have k0 := keeps p h0
  have k1 := keeps (p + 1) h1
  have k2 := keeps (p + 2) h2
  have k3 := keeps (p + 3) h3
  change after.cells (p + 1#64) = before.cells (p + 1#64) at k1
  change after.cells (p + 2#64) = before.cells (p + 2#64) at k2
  change after.cells (p + 3#64) = before.cells (p + 3#64) at k3
  change p.toNat % 4 = 0 ∧ after.canExec p 4 = true ∧ after.read32 p = _
  refine ⟨align, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, k0, k1, k2, k3] using exec
  · change before.read32 p = _ at word
    simpa [Memory.read32, Memory.read8, k0, k1, k2, k3] using word

/-- Fetch every instruction from the current executable memory. -/
inductive FetchTrace (base : BitVec 64) (scope : Access → Prop) : List Nat → State → State → Prop where
  | done (s : State) (loaded : HasImage base s.mem) : FetchTrace base scope [] s s
  | next {i : Nat} {rest : List Nat} {s final : State}
      (within : i < image.length)
      (running : s.status = .Running)
      (pc : s.pc = base + offset ⟨i, within⟩)
      (loaded : HasImage base s.mem)
      (access : ∀ a ∈ accesses s instructions[i]!, Grant s a ∧ scope a)
      (tail : FetchTrace base scope rest ((program base).evalInst instructions[i]! s) final) :
      FetchTrace base scope (i :: rest) s final

theorem fetchTrace_steps {scope : Access → Prop} {base : BitVec 64} {sites : List Nat} {s final : State}
    (trace : FetchTrace base scope sites s final) : Steps (program base) s final := by
  induction trace with
  | done s _ => exact .refl s
  | @next i rest s final within running pc loaded access tail ih =>
    have step : Step (program base) s ((program base).evalInst instructions[i]! s) := by
      apply Step.exec running
      rw [pc]
      simpa only [getElem!_pos instructions i (show i < instructions.length from within)] using
        fetch_instruction loaded ⟨i, within⟩
    exact .step step ih

private theorem trace_append {scope : Access → Prop} {base : BitVec 64} {xs ys : List Nat} {s mid final : State}
    (left : FetchTrace base scope xs s mid) (right : FetchTrace base scope ys mid final) :
    FetchTrace base scope (xs ++ ys) s final := by
  induction left with
  | done => exact right
  | next within running pc loaded access tail ih =>
    exact .next within running pc loaded access (ih right)

private theorem trace_cons {scope : Access → Prop} {base : BitVec 64} {i : Nat} {is : List Nat} {s : State}
    (within : i < image.length)
    (running : s.status = .Running) (pc : s.pc = base + offset ⟨i, within⟩)
    (loaded : HasImage base s.mem)
    (access : ∀ a ∈ accesses s instructions[i]!, Grant s a ∧ scope a)
    (tail : FetchTrace base scope is ((program base).evalInst instructions[i]! s)
      (run base is ((program base).evalInst instructions[i]! s))) :
    FetchTrace base scope (i :: is) s (run base (i :: is) s) :=
  .next within running pc loaded access tail

private theorem image_after_zeros {base : BitVec 64} (m : Memory) (p : BitVec 64)
    (loaded : HasImage base m) (first : m.canWrite (p + 8) 8 = true)
    (second : m.canWrite (p + 16) 8 = true) :
    HasImage base ((m.write64 (p + 8) 0).write64 (p + 16) 0) := by
  apply keep_image (keep_image loaded (write64_keeps_code m (p + 8) 0 first))
  apply write64_keeps_code
  simpa only [write64_canWrite] using second

local macro "next_site " start:ident active:ident " with " loaded:term
    " footprint " proof:term : tactic =>
  `(tactic|
    refine trace_cons (by decide) (by simp [$active:term])
      (by simp [offset, BitVec.add_assoc, $start:term]) $loaded $proof ?_ <;>
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ])

local macro "next_site " start:ident active:ident " with " loaded:term : tactic =>
  `(tactic| next_site $start $active with $loaded footprint
    (by simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ,
      accesses, List.not_mem_nil, false_implies, implies_true]))

-- Explicitly reduce membership to the one or two operands of the fetched instruction.
local macro "accesses_at " proof:term : term =>
  `(term| by
    intro access member
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ, accesses,
      List.mem_cons, List.not_mem_nil, or_false] at member
    first
    | subst access; exact $proof
    | rcases member with h | h <;> subst access <;> exact $proof)

set_option linter.unusedSimpArgs false in
private theorem load_start_trace (base : BitVec 64) (s : State) (read : Readable s)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (write : Writable s) :
    FetchTrace base (Scope s) (List.range 8) s (run base (List.range 8) s) := by
  have read0 := read.2 0
  have read1 := read.2 1
  have read2 := read.2 2
  have read3 := read.2 3
  have write8 := write 8 8 (by decide)
  have write16 := write 16 8 (by decide)
  have write24 := write 24 8 (by decide)
  change FetchTrace base (Scope s) [0, 1, 2, 3, 4, 5, 6, 7] s (run base [0, 1, 2, 3, 4, 5, 6, 7] s)
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc, write64_canWrite] using read.1 | simp only [Scope, Access.At, Bool.false_eq_true, if_false]; right; exact ⟨0, by decide, by simp⟩))
  rw [eval_load_x1]
  · next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc, write64_canWrite] using read0 | simp only [Scope, Access.At, Bool.false_eq_true, if_false, if_true]; left; exact ⟨0, by decide, by simp [Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc]⟩))
    rw [eval_load_x0]
    · next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc, write64_canWrite] using read1 | simp only [Scope, Access.At, Bool.false_eq_true, if_false, if_true]; left; exact ⟨8, by decide, by simp [Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc]⟩))
      rw [eval_load_x0]
      · next_site entry running with loaded footprint (accesses_at (by
            first
            | exact ⟨by simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc] using read2,
                by simp only [Scope, Access.At, Bool.false_eq_true, if_false, if_true];
                   left; exact ⟨16, by decide, by simp [Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc]⟩⟩
            | exact ⟨by simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc] using read3,
                by simp only [Scope, Access.At, Bool.false_eq_true, if_false, if_true];
                   left; exact ⟨24, by decide, by simp [Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc]⟩⟩))
        rw [eval_load_pair]
        · next_site entry running with loaded
          rw [eval_move_output]
          next_site entry running with loaded footprint (accesses_at (by
              first
              | exact ⟨by simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc] using write8,
                  by simp only [Scope, Access.At, Bool.false_eq_true, if_false, if_true];
                     exact ⟨8, by decide, by simp [Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc]⟩⟩
              | exact ⟨by simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc] using write16,
                  by simp only [Scope, Access.At, Bool.false_eq_true, if_false, if_true];
                     exact ⟨16, by decide, by simp [Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc]⟩⟩))
          rw [eval_zero_output]
          · have zero2 := image_after_zeros s.mem (s.readReg64 .x2) loaded write8 write16
            next_site entry running with (by simpa [Reg.x2, BitVec.add_assoc] using zero2) footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc, write64_canWrite] using write24 | simp only [Scope, Access.At, Bool.false_eq_true, if_false, if_true]; exact ⟨24, by decide, by simp [Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc]⟩))
            rw [eval_store_word]
            · have zero3 := keep_image zero2 (write64_keeps_code _ _ 0
                (by simpa only [write64_canWrite] using write24))
              next_site entry running with (by simpa [Reg.x2, BitVec.add_assoc] using zero3)
              rw [eval_advance]
              exact .done _ (by simpa [Reg.x2, BitVec.add_assoc] using zero3)
            · simpa [Reg.x2, write64_canWrite] using write24
          · simpa [Reg.x2] using write8
          · simpa [Reg.x2, BitVec.add_assoc] using write16
        · simpa [Reg.x0] using read2
        · simpa [Reg.x0, BitVec.add_assoc] using read3
      · simpa [Reg.x0] using read1
    · simpa [Reg.x0] using read0
  · simpa using read.1
private theorem image_after_two_words {base : BitVec 64} (m : Memory) (p : BitVec 64)
    (a b : BitVec 64) (loaded : HasImage base m) (first : m.canWrite p 8 = true)
    (second : m.canWrite (p + 8) 8 = true) :
    HasImage base ((m.write64 p a).write64 (p + 8) b) := by
  apply keep_image (keep_image loaded (write64_keeps_code m p a first))
  apply write64_keeps_code
  simpa only [write64_canWrite] using second

set_option linter.unusedSimpArgs false in
private theorem ip4_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 32)
    (family : s.readReg64 .x3 ≠ 6)
    (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (writeIP : s.mem.canWrite (s.readReg64 .x2 + 1) 4 = true)
    (scopeTag : scope ⟨true, s.readReg64 .x2, 1⟩)
    (scopeIP : scope ⟨true, s.readReg64 .x2 + 1, 4⟩) :
    FetchTrace base scope ipv4Sites s (run base ipv4Sites s) := by
  change FetchTrace base scope [8, 9, 10, 11, 12, 13] s (run base [8, 9, 10, 11, 12, 13] s)
  next_site entry running with loaded
  rw [eval_compare]
  next_site entry running with loaded
  rw [eval_branch_family]
  have nz : (s.readReg64 .x3 == 6) = false := by simpa using family
  simp only [advancePC_pstate, setPState_pstate, eq_flag, nz, Bool.false_eq_true, if_false]
  next_site entry running with loaded
  rw [eval_literal32]
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using tag | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeTag))
  rw [eval_store_byte]
  · have imageTag := keep_image loaded (write_byte_keeps_code s.mem _ 4 tag)
    next_site entry running with (by simpa [Reg.x2] using imageTag) footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using writeIP | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeIP))
    rw [eval_store_ipv4]
    · have imageIP := keep_image imageTag (write32_keeps_code _ _ ((s.readReg64 .x8).truncate 32)
        (by simpa only [write8_canWrite] using writeIP))
      next_site entry running with (by simpa [Reg.x2, Reg.x8] using imageIP)
      rw [eval_branch]
      exact .done _ (by simpa [Reg.x2, Reg.x8] using imageIP)
    · simpa [Reg.x2, write8_canWrite] using writeIP
  · simpa [Reg.x2] using tag

set_option linter.unusedSimpArgs false in
private theorem ip6_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 32)
    (family : s.readReg64 .x3 = 6)
    (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x2 + 1) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x2 + 9) 8 = true)
    (scopeTag : scope ⟨true, s.readReg64 .x2, 1⟩)
    (scopeFirst : scope ⟨true, s.readReg64 .x2 + 1, 8⟩)
    (scopeSecond : scope ⟨true, s.readReg64 .x2 + 9, 8⟩) :
    FetchTrace base scope ipv6Sites s (run base ipv6Sites s) := by
  change FetchTrace base scope [8, 9, 14, 15, 16] s (run base [8, 9, 14, 15, 16] s)
  next_site entry running with loaded
  rw [eval_compare]
  next_site entry running with loaded
  rw [eval_branch_family]
  have equal : (s.readReg64 .x3 == 6) = true := by simpa using family
  simp only [advancePC_pstate, setPState_pstate, eq_flag, equal, if_true]
  next_site entry running with loaded
  rw [eval_literal32]
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using tag | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeTag))
  rw [eval_store_byte]
  · have imageTag := keep_image loaded (write_byte_keeps_code s.mem _ 41 tag)
    next_site entry running with (by simpa [Reg.x2] using imageTag) footprint (accesses_at (by first | exact ⟨by simpa [Grant, Reg.x2, write8_canWrite] using writeFirst, by simpa [Reg.x2] using scopeFirst⟩ | exact ⟨by simpa [Grant, Reg.x2, write8_canWrite, BitVec.add_assoc] using writeSecond, by simpa [Reg.x2, BitVec.add_assoc] using scopeSecond⟩))
    rw [eval_store_ipv6]
    · have imageIP := image_after_two_words (s.mem.write8 (s.readReg64 .x2) 41)
        (s.readReg64 .x2 + 1) (s.readReg64 .x8) (s.readReg64 .x9) imageTag
        (by simpa only [write8_canWrite] using writeFirst)
        (by simpa [write8_canWrite, BitVec.add_assoc] using writeSecond)
      exact .done _ (by simpa [Reg.x2, Reg.x8, Reg.x9] using imageIP)
    · simpa [Reg.x2, write8_canWrite] using writeFirst
    · simpa [Reg.x2, write8_canWrite, BitVec.add_assoc] using writeSecond
  · simpa [Reg.x2] using tag
private theorem image_after_two_bytes {base : BitVec 64} (m : Memory) (p : BitVec 64)
    (a b : BitVec 8) (loaded : HasImage base m) (first : m.canWrite p 1 = true)
    (second : m.canWrite (p + 1) 1 = true) :
    HasImage base ((m.write8 p a).write8 (p + 1) b) := by
  apply keep_image (keep_image loaded (write_byte_keeps_code m p a first))
  apply write_byte_keeps_code
  simpa only [write8_canWrite] using second

set_option linter.unusedSimpArgs false in
private theorem tcp_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 68)
    (tcp : s.readReg64 .x6 = 0) (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (scopeTag : scope ⟨true, s.readReg64 .x2, 1⟩) :
    FetchTrace base scope tcpSites s (run base tcpSites s) := by
  change FetchTrace base scope [17, 18, 19, 20] s (run base [17, 18, 19, 20] s)
  next_site entry running with loaded
  rw [eval_cbz]
  have selector : (s.readReg64 .x6 == 0) = true := by simpa using tcp
  simp only [selector, show (true != true) = false from rfl, Bool.false_eq_true, if_false]
  next_site entry running with loaded
  rw [eval_literal32]
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using tag | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeTag))
  rw [eval_store_byte]
  · have imageTag := keep_image loaded (write_byte_keeps_code s.mem _ 6 tag)
    next_site entry running with (by simpa [Reg.x2] using imageTag)
    rw [eval_branch]
    exact .done _ (by simpa [Reg.x2] using imageTag)
  · simpa [Reg.x2] using tag

set_option linter.unusedSimpArgs false in
private theorem udp_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 68)
    (quic : s.readReg64 .x6 ≠ 0) (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (next : s.mem.canWrite (s.readReg64 .x2 + 1) 1 = true)
    (scopeFirst : scope ⟨true, s.readReg64 .x2, 1⟩)
    (scopeSecond : scope ⟨true, s.readReg64 .x2 + 1, 1⟩) :
    FetchTrace base scope udpSites s (run base udpSites s) := by
  change FetchTrace base scope [17, 21, 22, 23, 24] s (run base [17, 21, 22, 23, 24] s)
  next_site entry running with loaded
  rw [eval_cbz]
  have selector : (s.readReg64 .x6 == 0) = false := by simpa using quic
  simp only [selector, show (false != true) = true from rfl, if_true]
  next_site entry running with loaded
  rw [eval_literal32]
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using tag | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeFirst))
  rw [eval_store_byte]
  · have imageTag := keep_image loaded (write_byte_keeps_code s.mem _ 145 tag)
    next_site entry running with (by simpa [Reg.x2] using imageTag)
    rw [eval_literal32]
    next_site entry running with (by simpa [Reg.x2] using imageTag) footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using next | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeSecond))
    rw [eval_store_byte]
    · exact .done _ (by
        simpa [Reg.x2] using image_after_two_bytes s.mem _ 145 2 loaded tag next)
    · simpa [Reg.x2, write8_canWrite] using next
  · simpa [Reg.x2] using tag

set_option linter.unusedSimpArgs false in
private theorem port_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 100)
    (hi : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (lo : s.mem.canWrite (s.readReg64 .x2 + 1) 1 = true)
    (scopeFirst : scope ⟨true, s.readReg64 .x2, 1⟩)
    (scopeSecond : scope ⟨true, s.readReg64 .x2 + 1, 1⟩) :
    FetchTrace base scope portSites s (run base portSites s) := by
  change FetchTrace base scope [25, 26, 27] s (run base [25, 26, 27] s)
  next_site entry running with loaded
  rw [eval_shift_port]
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using hi | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeFirst))
  rw [eval_store_byte]
  · have imageHi := keep_image loaded (write_byte_keeps_code s.mem _
      (((s.readReg64 .x7) >>> 8).truncate 8) hi)
    next_site entry running with (by simpa [Reg.x2, Reg.x7] using imageHi) footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using lo | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeSecond))
    rw [eval_store_byte]
    · exact .done _ (by
        simpa [Reg.x2, Reg.x7] using image_after_two_bytes s.mem _
          (((s.readReg64 .x7) >>> 8).truncate 8) ((s.readReg64 .x7).truncate 8) loaded hi lo)
    · simpa [Reg.x2, write8_canWrite] using lo
  · simpa [Reg.x2] using hi

set_option linter.unusedSimpArgs false in
private theorem end_tcp_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 112) :
    FetchTrace base scope endTcpSites s (run base endTcpSites s) := by
  change FetchTrace base scope [28] s (run base [28] s)
  next_site entry running with loaded
  rw [eval_cbz]
  split <;> exact .done _ loaded

set_option linter.unusedSimpArgs false in
private theorem end_quic_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 112)
    (quic : s.readReg64 .x6 ≠ 0) (tag : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (next : s.mem.canWrite (s.readReg64 .x2 + 1) 1 = true)
    (scopeFirst : scope ⟨true, s.readReg64 .x2, 1⟩)
    (scopeSecond : scope ⟨true, s.readReg64 .x2 + 1, 1⟩) :
    FetchTrace base scope endQuicSites s (run base endQuicSites s) := by
  change FetchTrace base scope [28, 29, 30, 31, 32] s (run base [28, 29, 30, 31, 32] s)
  next_site entry running with loaded
  rw [eval_cbz]
  have selector : (s.readReg64 .x6 == 0) = false := by simpa using quic
  simp only [selector, show (false != false) = false from rfl, Bool.false_eq_true, if_false]
  next_site entry running with loaded
  rw [eval_literal32]
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using tag | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeFirst))
  rw [eval_store_byte]
  · have imageTag := keep_image loaded (write_byte_keeps_code s.mem _ 205 tag)
    next_site entry running with (by simpa [Reg.x2] using imageTag)
    rw [eval_literal32]
    next_site entry running with (by simpa [Reg.x2] using imageTag) footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using next | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeSecond))
    rw [eval_store_byte]
    · exact .done _ (by
        simpa [Reg.x2] using image_after_two_bytes s.mem _ 205 3 loaded tag next)
    · simpa [Reg.x2, write8_canWrite] using next
  · simpa [Reg.x2] using tag

set_option linter.unusedSimpArgs false in
private theorem return_trace (base : BitVec 64) (s : State) {scope : Access → Prop}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base + 132)
    (grant : s.mem.canWrite (s.readReg64 .x0) 8 = true)
    (scopeResult : scope ⟨true, s.readReg64 .x0, 8⟩) :
    FetchTrace base scope returnSites s (run base returnSites s) := by
  change FetchTrace base scope [33, 34, 35, 36, 37] s (run base [33, 34, 35, 36, 37] s)
  next_site entry running with loaded
  rw [eval_difference]
  next_site entry running with loaded
  rw [eval_sub_eight]
  next_site entry running with loaded footprint (accesses_at (by constructor <;> first | simpa [Grant, Reg.x2, Reg.x0, write8_canWrite, BitVec.add_assoc] using grant | simpa [Reg.x2, Reg.x0, BitVec.add_assoc] using scopeResult))
  rw [eval_store_word]
  · have imageLength := keep_image loaded (write64_keeps_code s.mem (s.readReg64 .x0)
      (s.readReg64 .x2 - s.readReg64 .x0 - 8) grant)
    next_site entry running with (by simpa [Reg.x0, Reg.x2] using imageLength)
    rw [eval_zero_status]
    next_site entry running with (by simpa [Reg.x0, Reg.x2] using imageLength)
    rw [eval_return]
    exact .done _ (by simpa [Reg.x0, Reg.x2] using imageLength)
  · simpa [Reg.x0] using grant
theorem FetchTrace.final_image {scope : Access → Prop} {base : BitVec 64} {sites : List Nat} {s final : State}
    (trace : FetchTrace base scope sites s final) : HasImage base final.mem := by
  induction trace with
  | done _ loaded => exact loaded
  | next _ _ _ _ _ _ ih => exact ih

private theorem output_scope (s : State) (off width : Nat) (fit : off + width ≤ 32) :
    Scope s ⟨true, s.readReg64 .x2 + BitVec.ofNat 64 off, width⟩ :=
  ⟨off, fit, rfl⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
theorem fetched_replay (base : BitVec 64) (s : State) (read : Readable s)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (write : Writable s) :
    FetchTrace base (Scope s) (path (ipv6 s) (quic s)) s (run base (path (ipv6 s) (quic s)) s) := by
  have w0 := write 0 8 (by decide)
  have w8 := write 8 1 (by decide)
  have w9a := write 9 4 (by decide)
  have w9b := write 9 8 (by decide)
  have w13 := write 13 1 (by decide)
  have w14 := write 14 1 (by decide)
  have w15 := write 15 1 (by decide)
  have w16 := write 16 1 (by decide)
  have w17a := write 17 1 (by decide)
  have w17b := write 17 8 (by decide)
  have w18 := write 18 1 (by decide)
  have w25 := write 25 1 (by decide)
  have w26 := write 26 1 (by decide)
  have w27 := write 27 1 (by decide)
  have w28 := write 28 1 (by decide)
  have w29 := write 29 1 (by decide)
  have w30 := write 30 1 (by decide)
  have startTrace := load_start_trace base s read loaded running entry write
  have startEval := start base s read write
  have w0' : s.mem.canWrite (s.readReg64 .x2) 8 = true := by simpa using w0
  let startState := run base (List.range 8) s
  have beforeIP : HasImage base startState.mem := startTrace.final_image
  have pcIP : startState.pc = base + 32 := by simp [startState, startEval, entry]
  have runningIP : startState.status = .Running := by simp [startState, startEval, running]
  have ipv6_eq : ipv6 s = true ↔ startState.readReg64 .x3 = 6 := by
    simp [startState, startEval, ipv6, Reg.x0]
  have wIP : startState.mem.canWrite (startState.readReg64 .x2) 1 = true := by
    simpa [startState, startEval, Reg.x2, zeroField, write64_canWrite] using w8
  have v4w : startState.mem.canWrite (startState.readReg64 .x2 + 1) 4 = true := by
    simpa [startState, startEval, Reg.x2, zeroField, write64_canWrite, BitVec.add_assoc] using w9a
  have v6w1 : startState.mem.canWrite (startState.readReg64 .x2 + 1) 8 = true := by
    simpa [startState, startEval, Reg.x2, zeroField, write64_canWrite, BitVec.add_assoc] using w9b
  have v6w2 : startState.mem.canWrite (startState.readReg64 .x2 + 9) 8 = true := by
    simpa [startState, startEval, Reg.x2, zeroField, write64_canWrite, BitVec.add_assoc] using w17b
  let ipSites := if ipv6 s then ipv6Sites else ipv4Sites
  let transportSites := if quic s then udpSites else tcpSites
  let endSites := if quic s then endQuicSites else endTcpSites
  let transportState := run base ipSites startState
  let portState := run base transportSites transportState
  let endState := run base portSites portState
  let returnState := run base endSites endState
  have selector_eq : quic s = true ↔ s.mem.read64 (s.readReg64 .x1) ≠ 0 := by
    simp [quic]
  have topo :
      path (ipv6 s) (quic s) =
        List.range 8 ++ ipSites ++ transportSites ++ portSites ++ endSites ++ returnSites :=
    path_segments _ _
  rw [topo]
  simp only [run_append]
  change FetchTrace base (Scope s) _ s (run base returnSites returnState)
  by_cases ipCase : ipv6 s <;> by_cases quicCase : quic s
  all_goals
    have scopeIP : Scope s ⟨true, startState.readReg64 .x2, 1⟩ := by
      simpa [startState, startEval, Reg.x2, zeroField, BitVec.add_assoc] using (output_scope s 8 1 (by decide))
    have scopeV4 : Scope s ⟨true, startState.readReg64 .x2 + 1, 4⟩ := by
      simpa [startState, startEval, Reg.x2, zeroField, BitVec.add_assoc] using (output_scope s 9 4 (by decide))
    have scopeV6a : Scope s ⟨true, startState.readReg64 .x2 + 1, 8⟩ := by
      simpa [startState, startEval, Reg.x2, zeroField, BitVec.add_assoc] using (output_scope s 9 8 (by decide))
    have scopeV6b : Scope s ⟨true, startState.readReg64 .x2 + 9, 8⟩ := by
      simpa [startState, startEval, Reg.x2, zeroField, BitVec.add_assoc] using (output_scope s 17 8 (by decide))
    have ipTrace : FetchTrace base (Scope s) ipSites startState transportState := by
      unfold transportState ipSites
      simp only [ipCase, if_true, if_false, Bool.false_eq_true, not_false_eq_true]
      first
      | exact ip6_trace base startState beforeIP runningIP pcIP (ipv6_eq.mp ipCase) wIP v6w1 v6w2 scopeIP scopeV6a scopeV6b
      | exact ip4_trace base startState beforeIP runningIP pcIP (fun h => ipCase (ipv6_eq.mpr h)) wIP v4w scopeIP scopeV4
    have ipEval := by
      first
      | exact ip6_effect base startState (ipv6_eq.mp ipCase) wIP v6w1 v6w2
      | exact ip4_effect base startState (fun h => ipCase (ipv6_eq.mpr h)) wIP v4w
    have transportEval : transportState =
        run base (if ipv6 s then ipv6Sites else ipv4Sites) startState := rfl
    simp only [ipCase, if_true, if_false, Bool.false_eq_true, not_false_eq_true, ipEval] at transportEval
    have transportPC : transportState.pc = base + 68 := by
      simp [transportEval, startState, startEval, entry, BitVec.add_assoc]
    have transportRunning : transportState.status = .Running := by
      simp [transportEval, startState, startEval, running]
    have transportSelector : transportState.readReg64 .x6 = s.mem.read64 (s.readReg64 .x1) := by
      simp [transportEval, startState, startEval, Reg.x1, Reg.x6]
    have transportPermission : transportState.mem.canWrite (transportState.readReg64 .x2) 1 = true := by
      first
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w13
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w25
    have transportNext : transportState.mem.canWrite (transportState.readReg64 .x2 + 1) 1 = true := by
      first
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w14
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w26
    have scopeTransport : Scope s ⟨true, transportState.readReg64 .x2, 1⟩ := by
      first
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 13 1 (by decide))
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 25 1 (by decide))
    have scopeTransportNext : Scope s ⟨true, transportState.readReg64 .x2 + 1, 1⟩ := by
      first
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 14 1 (by decide))
      | simpa [transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 26 1 (by decide))
    have protocolTrace : FetchTrace base (Scope s) transportSites transportState portState := by
      unfold portState transportSites
      simp only [quicCase, if_true, if_false, Bool.false_eq_true, not_false_eq_true]
      first
      | exact udp_trace base transportState ipTrace.final_image transportRunning
          transportPC (by rw [transportSelector]; exact selector_eq.mp quicCase)
          transportPermission transportNext scopeTransport scopeTransportNext
      | exact tcp_trace base transportState ipTrace.final_image transportRunning
          transportPC (by rw [transportSelector]; exact Classical.byContradiction (fun h => quicCase (selector_eq.mpr h)))
          transportPermission scopeTransport
    have protocolEval := by
      first
      | exact udp_effect base transportState (by rw [transportSelector]; exact selector_eq.mp quicCase)
          transportPermission transportNext
      | exact tcp_effect base transportState
          (by rw [transportSelector]; exact Classical.byContradiction (fun h => quicCase (selector_eq.mpr h))) transportPermission
    have portEval : portState =
        run base (if quic s then udpSites else tcpSites) transportState := rfl
    simp only [quicCase, if_true, if_false, Bool.false_eq_true, not_false_eq_true, protocolEval] at portEval
    have portPC : portState.pc = base + 100 := by simp [portEval, transportPC, BitVec.add_assoc]
    have portRunning : portState.status = .Running := by simp [portEval, transportRunning]
    have portFirst : portState.mem.canWrite (portState.readReg64 .x2) 1 = true := by
      first
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w14
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w15
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w26
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w27
    have portSecond : portState.mem.canWrite (portState.readReg64 .x2 + 1) 1 = true := by
      first
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w15
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w16
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w27
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, ipMem,
          write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w28
    have scopePortFirst : Scope s ⟨true, portState.readReg64 .x2, 1⟩ := by
      first
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 14 1 (by decide))
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 15 1 (by decide))
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 26 1 (by decide))
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 27 1 (by decide))
    have scopePortSecond : Scope s ⟨true, portState.readReg64 .x2 + 1, 1⟩ := by
      first
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 15 1 (by decide))
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 16 1 (by decide))
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 27 1 (by decide))
      | simpa [portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 28 1 (by decide))
    have bodyTrace := port_trace base portState protocolTrace.final_image portRunning portPC portFirst portSecond scopePortFirst scopePortSecond
    have endEval := port_effect base portState portFirst portSecond
    have endPC : endState.pc = base + 112 := by simp [endState, endEval, portPC, BitVec.add_assoc]
    have endRunning : endState.status = .Running := by simp [endState, endEval, portRunning]
    have endSelector : endState.readReg64 .x6 = s.mem.read64 (s.readReg64 .x1) := by
      simp [endState, endEval, portEval, transportSelector, Reg.x6]
    have tailTrace : FetchTrace base (Scope s) endSites endState returnState := by
      unfold returnState endSites
      simp only [quicCase, if_true, if_false, Bool.false_eq_true, not_false_eq_true]
      first
      | apply end_quic_trace base endState bodyTrace.final_image endRunning endPC
        · rw [endSelector]
          exact selector_eq.mp quicCase
        · first
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w17a
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w29
        · first
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w18
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w30
        · first
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 17 1 (by decide))
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 29 1 (by decide))
        · first
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 18 1 (by decide))
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem] using (output_scope s 30 1 (by decide))
      | exact end_tcp_trace base endState bodyTrace.final_image endRunning endPC
    have tailEval := by
      first
      | have ch : endState.readReg64 .x6 ≠ 0 := by rw [endSelector]; exact selector_eq.mp quicCase
        refine end_quic_effect base endState ch ?_ ?_
        · first
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w17a
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w29
        · first
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w18
          | simpa [endState, endEval, portEval, transportEval, startState, startEval, Reg.x2,
              zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w30
      | exact end_tcp_effect base endState (by
          rw [endSelector]
          exact Classical.byContradiction (fun h => quicCase (selector_eq.mpr h)))
    have retEval : returnState = run base (if quic s then endQuicSites else endTcpSites) endState := rfl
    simp only [quicCase, if_true, if_false, Bool.false_eq_true, not_false_eq_true, tailEval] at retEval
    have retPC : returnState.pc = base + 132 := by simp [retEval, endPC, BitVec.add_assoc]
    have retRunning : returnState.status = .Running := by simp [retEval, endRunning]
    have retGrant : returnState.mem.canWrite (returnState.readReg64 .x0) 8 = true := by
      simpa [retEval, endState, endEval, portEval, transportEval, startState, startEval, Reg.x0, Reg.x2,
        zeroField, ipMem, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc] using w0'
    have scopeResult : Scope s ⟨true, returnState.readReg64 .x0, 8⟩ := by
      simpa [retEval, endState, endEval, portEval, transportEval, startState, startEval, Reg.x2, zeroField, BitVec.add_assoc, ipMem, Reg.x0] using (output_scope s 0 8 (by decide))
    have retTrace := return_trace base returnState tailTrace.final_image retRunning retPC retGrant scopeResult
    exact trace_append (trace_append (trace_append (trace_append
      (trace_append startTrace ipTrace) protocolTrace) bodyTrace) tailTrace) retTrace

theorem fetchTrace_until_return {scope : Access → Prop} {base caller : BitVec 64} {sites : List Nat} {s final : State}
    (trace : FetchTrace base scope sites s final)
    (returnSeparate : ∀ i : Fin image.length, base + offset i ≠ caller) :
    StepsUntil (program base) (fun state => state.pc = caller) s final := by
  induction trace with
  | done s _ => exact .refl s
  | @next i rest s final within running pc loaded access tail ih =>
    refine .step (by rw [pc]; exact returnSeparate ⟨i, within⟩) ?_ ih
    apply Step.exec running
    rw [pc]
    simpa only [getElem!_pos instructions i (show i < instructions.length from within)] using
      fetch_instruction loaded ⟨i, within⟩


def memoryTrace (base : BitVec 64) : List Nat → State → List Access
  | [], _ => []
  | i :: rest, s => accesses s instructions[i]! ++
      memoryTrace base rest ((program base).evalInst instructions[i]! s)

private theorem memoryTrace_append (base : BitVec 64) (left right : List Nat) (s : State) :
    memoryTrace base (left ++ right) s =
      memoryTrace base left s ++ memoryTrace base right (run base left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons i rest ih => simp [memoryTrace, run, ih, List.append_assoc]

/-- Access order and addresses are functions of the public buffer pointers and selectors. -/
def publicMemoryTrace (s : State) : List Access :=
  let input := s.readReg64 .x0
  let selector := s.readReg64 .x1
  let out := s.readReg64 .x2
  let v6 := ipv6 s
  let q := quic s
  let transport := out + (if v6 then 25 else 13)
  let port := transport + (if q then 2 else 1)
  [⟨false, selector, 8⟩, ⟨false, input, 8⟩, ⟨false, input + 8, 8⟩,
    ⟨false, input + 16, 8⟩, ⟨false, input + 24, 8⟩,
    ⟨true, out + 8, 8⟩, ⟨true, out + 16, 8⟩, ⟨true, out + 24, 8⟩,
    ⟨true, out + 8, 1⟩] ++
    (if v6 then [⟨true, out + 9, 8⟩, ⟨true, out + 17, 8⟩] else [⟨true, out + 9, 4⟩]) ++
    (if q then [⟨true, transport, 1⟩, ⟨true, transport + 1, 1⟩] else [⟨true, transport, 1⟩]) ++
    [⟨true, port, 1⟩, ⟨true, port + 1, 1⟩] ++
    (if q then [⟨true, port + 2, 1⟩, ⟨true, port + 3, 1⟩] else []) ++ [⟨true, out, 8⟩]

private theorem eval_compare_word (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x3 6#12 false) s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x3) (~~~(6#64)) true).2).advancePC :=
  eval_compare base s

private theorem eval_branch_word (base : BitVec 64) (s : State) :
    (program base).evalInst (.bCond .EQ 20#64) s =
      if s.pstate.z then s.setPC (s.pc + 20#64) else s.advancePC :=
  eval_branch_family base s

private theorem public_eq_flag (a : BitVec 64) :
    (AddWithCarry64 a 18446744073709551609#64 true).2.z = (a == 6#64) :=
  eq_flag a

private theorem eval_byte_word (base : BitVec 64) (s : State) (source : Reg)
    (writable : s.mem.canWrite (s.readReg64 .x2) 1 = true) :
    (program base).evalInst (.str .B8 source (.PostIndex .x2 1#64)) s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x2) ((s.readReg64 source).truncate 8))).writeReg64
        .x2 (s.readReg64 .x2 + 1#64)).advancePC :=
  eval_store_byte base s source writable

private theorem eval_ipv4_word (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x2) 4 = true) :
    (program base).evalInst (.str .W32 .x8 (.PostIndex .x2 4#64)) s =
      ((s.setMem (s.mem.write32 (s.readReg64 .x2) ((s.readReg64 .x8).truncate 32))).writeReg64
        .x2 (s.readReg64 .x2 + 4#64)).advancePC :=
  eval_store_ipv4 base s writable

private theorem eval_sub_word (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUB .x2 .x2 8#12 false) s =
      (s.writeReg64 .x2 (s.readReg64 .x2 - 8#64)).advancePC :=
  eval_sub_eight base s

private theorem eval_clear_pair (base : BitVec 64) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x0 + 8#64) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x0 + 16#64) 8 = true) :
    (program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x0 8#64)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x0 + 8#64) 0).write64
        (s.readReg64 .x0 + 16#64) 0)).advancePC := by
  simpa [BitVec.add_assoc] using eval_zero_output base s first
    (by simpa [BitVec.add_assoc] using second)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem memoryTrace_public (base : BitVec 64) (s : State) (read : Readable s) (write : Writable s) :
    memoryTrace base (path (ipv6 s) (quic s)) s = publicMemoryTrace s := by
  have read0 := read.2 0
  have read1 := read.2 1
  have read2 := read.2 2
  have read3 := read.2 3
  change s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true at read3
  have readSelector := read.1
  have w0 := write 0 8 (by decide)
  have w8 := write 8 1 (by decide)
  have w9a := write 9 4 (by decide)
  have w9b := write 9 8 (by decide)
  have w13 := write 13 1 (by decide)
  have w14 := write 14 1 (by decide)
  have w15 := write 15 1 (by decide)
  have w16 := write 16 1 (by decide)
  have w17a := write 17 1 (by decide)
  have w17b := write 17 8 (by decide)
  have w18 := write 18 1 (by decide)
  have w25 := write 25 1 (by decide)
  have w26 := write 26 1 (by decide)
  have w27 := write 27 1 (by decide)
  have w28 := write 28 1 (by decide)
  have w29 := write 29 1 (by decide)
  have w30 := write 30 1 (by decide)
  have w8wide := write 8 8 (by decide)
  have w16wide := write 16 8 (by decide)
  have w24wide := write 24 8 (by decide)
  simp only [publicMemoryTrace, path_segments, memoryTrace_append, run_append, start base s read write]
  by_cases ipv6Test : ipv6 s <;> by_cases quicTest : quic s
  all_goals simp only [ipv6Test, quicTest, if_true, if_false, Bool.false_eq_true, not_false_eq_true]
  all_goals first | rw [ip6_effect] | rw [ip4_effect]
  all_goals try first | rw [tcp_effect] | rw [udp_effect]
  all_goals try rw [port_effect]
  all_goals try first | rw [end_tcp_effect] | rw [end_quic_effect]
  all_goals simp [ipv6, quic, ipMem, zeroField, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x6, Reg.x7,
    Reg.x8, Reg.x9, write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc, ipv6Test, quicTest] at *
  all_goals try simp_all
  all_goals
    simp_all [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl, ipv4Sites, ipv6Sites, tcpSites, udpSites,
      portSites, endTcpSites, endQuicSites, returnSites, memoryTrace, instructions, accesses,
      eval_load_x0, eval_load_x1, eval_load_pair, eval_move_output, eval_clear_pair, eval_store_word,
      eval_advance, eval_compare_word, public_eq_flag, eval_branch_word, eval_literal32, eval_byte_word, eval_ipv4_word,
      eval_store_ipv6, eval_branch, eval_cbz, eval_shift_port, eval_difference, eval_sub_word,
      ipv6, quic, ipMem, zeroField, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x6, Reg.x7, Reg.x8, Reg.x9,
      write8_canWrite, write32_canWrite, write64_canWrite, BitVec.add_assoc]

theorem publicMemoryTrace_eq (s t : State) (family : ipv6 s = ipv6 t) (transport : quic s = quic t)
    (input : s.readReg64 .x0 = t.readReg64 .x0) (selector : s.readReg64 .x1 = t.readReg64 .x1)
    (output : s.readReg64 .x2 = t.readReg64 .x2) : publicMemoryTrace s = publicMemoryTrace t := by
  simp [publicMemoryTrace, family, transport, input, selector, output]

theorem path_bound (v6 q : Bool) : (path v6 q).length ≤ 32 := by
  cases v6 <;> cases q <;> decide +kernel

/-- The program uses the same instruction sites for the same public selectors. -/
theorem public_path (s t : State) (family : ipv6 s = ipv6 t) (transport : quic s = quic t) :
    path (ipv6 s) (quic s) = path (ipv6 t) (quic t) := by
  rw [family, transport]

theorem FetchTrace.result {scope : Access → Prop} {base : BitVec 64} {sites : List Nat} {s final : State}
    (trace : FetchTrace base scope sites s final) : final = run base sites s := by
  induction trace with
  | done => rfl
  | next _ _ _ _ _ _ ih => exact ih

/-- The inspected image returns for every readable record and writable fixed output. -/
theorem baseline (base : BitVec 64) (s : State) (read : Readable s)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (write : Writable s)
    (returnSeparate : ∀ i : Fin image.length, base + offset i ≠ s.readReg64 .lr) :
    ∃ final, StepsUntil (program base) (fun state => state.pc = s.readReg64 .lr) s final ∧
      final.pc = s.readReg64 .lr ∧ final.status = .Running ∧ final.sp = s.sp ∧
      final.readReg64 .x0 = 0 ∧
      (final.mem.readBytes (s.readReg64 .x2) 32).map BitVec.toNat = referenceOutput s ∧
      (∀ a, (∀ i < 32, a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i) →
        final.mem.cells a = s.mem.cells a) ∧
      (∀ r, r ∉ clobbered → final.readReg64 r = s.readReg64 r) ∧
      ambient final = ambient s ∧
      ∃ sites, sites.length ≤ 32 ∧ sites = path (ipv6 s) (quic s) ∧
        FetchTrace base (Scope s) sites s final := by
  let final := run base (path (ipv6 s) (quic s)) s
  have trace := fetched_replay base s read loaded running entry write
  obtain ⟨mem, pc, value, sp, status, saved, context⟩ := replay_effect base s read write
  refine ⟨final, fetchTrace_until_return trace returnSeparate, pc, status.trans running, sp, value, ?_, ?_, saved, context, _, path_bound _ _, rfl, trace⟩
  · rw [show final.mem = expectedMem s from mem]
    exact expected_bytes s
  · intro a apart
    rw [show final.mem = expectedMem s from mem]
    exact expected_frame s a apart

#print axioms baseline

end Libp2p.Observed.ARM64
