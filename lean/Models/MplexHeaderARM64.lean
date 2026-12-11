import Models.VarintPutARM64
import Arm64.Trusted.ISA.Semantics

namespace Libp2p.MplexHeader.ARM64

open Arm64

def branchImmediate (delta : BitVec 64) : BitVec 26 := delta.extractLsb' 2 26

def branchDisplacement (imm : BitVec 26) : BitVec 64 := imm.signExtend 64 <<< (2 : Nat)

def branchWord (imm : BitVec 26) : BitVec 32 := 0x25#6 ++ imm

private theorem mask_mismatch (imm : BitVec 26) (mask expected : BitVec 32) (bit : Nat)
    (high : 26 ≤ bit) (different : ((branchWord 0 &&& mask).getLsbD bit) ≠ expected.getLsbD bit) :
    (branchWord imm &&& mask == expected) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  apply different
  have bits := congrArg (fun w : BitVec 32 => w.getLsbD bit) eq
  simpa only [branchWord, BitVec.getLsbD_and, BitVec.getLsbD_append, Nat.not_lt.mpr high, if_false]
    using bits

private theorem branch_mask (imm : BitVec 26) :
    (branchWord imm &&& 0x7c000000#32) = 0x14000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit _
  change ((0x25#6 ++ imm) &&& (0x1f#6 ++ 0#26)).getLsbD bit =
    (0x05#6 ++ 0#26).getLsbD bit
  by_cases low : bit < 26
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, if_pos low, BitVec.getLsbD_zero, Bool.and_false]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, low, if_false]
    change ((0x25#6).getLsbD (bit - 26) && (0x1f#6).getLsbD (bit - 26)) =
      (0x05#6).getLsbD (bit - 26)
    rw [← BitVec.getLsbD_and]
    rfl

theorem decode_branch (imm : BitVec 26) :
    decode (branchWord imm) = some (.bl (branchDisplacement imm)) := by
  have nop : (branchWord imm == 0xd503201f#32) = false := by
    simpa only [BitVec.and_allOnes] using
      mask_mismatch imm (BitVec.allOnes 32) 0xd503201f#32 30 (by decide) (by decide +kernel)
  have link : (branchWord imm).getLsbD 31 = true := by
    simp only [branchWord, BitVec.getLsbD_append]
    rfl
  have field : (branchWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    simp only [branchWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, if_true,
      bound, decide_true, Bool.true_and, Nat.zero_add]
  have svc := mask_mismatch imm 0xffe0001f#32 0xd4000001#32 30 (by decide) (by decide +kernel)
  have brk := mask_mismatch imm 0xffe0001f#32 0xd4200000#32 30 (by decide) (by decide +kernel)
  have hint := mask_mismatch imm 0xfffff01f#32 0xd503201f#32 30 (by decide) (by decide +kernel)
  have udf := mask_mismatch imm 0xffff0000#32 0x0#32 31 (by decide) (by decide +kernel)
  have zeroBlock := mask_mismatch imm 0xffffffe0#32 0xd50b7420#32 30 (by decide) (by decide +kernel)
  have adr := mask_mismatch imm 0x1f000000#32 0x10000000#32 26 (by decide) (by decide +kernel)
  have addSub := mask_mismatch imm 0x1f800000#32 0x11000000#32 26 (by decide) (by decide +kernel)
  have logic := mask_mismatch imm 0x1f800000#32 0x12000000#32 26 (by decide) (by decide +kernel)
  have wide := mask_mismatch imm 0x1f800000#32 0x12800000#32 26 (by decide) (by decide +kernel)
  have bitField := mask_mismatch imm 0x1f800000#32 0x13000000#32 26 (by decide) (by decide +kernel)
  have extract := mask_mismatch imm 0x7f800000#32 0x13800000#32 26 (by decide) (by decide +kernel)
  simp only [decode, nop, svc, brk, hint, udf, zeroBlock, adr, addSub, logic, wide,
    bitField, extract, Bool.false_and, Bool.false_eq_true, if_false, branch_mask,
    beq_self_eq_true, link, if_true, field, branchDisplacement]

class Placement where
  delta : BitVec 64
  firstFits : branchDisplacement (branchImmediate (delta - 12#64)) = delta - 12#64
  secondFits : branchDisplacement (branchImmediate (delta - 28#64)) = delta - 28#64

instance fixedPlacement : Placement := ⟨-0x65c0, by decide +kernel, by decide +kernel⟩

variable [placement : Placement]

def firstDelta : BitVec 64 := placement.delta - 12#64

def secondDelta : BitVec 64 := placement.delta - 28#64

def words : List (BitVec 32) :=
  [0xa9be7bfd, 0x910003fd, 0xa90107e0, branchWord (branchImmediate firstDelta), 0xa94107e0,
   0x91002000, 0x91006021, branchWord (branchImmediate secondDelta), 0xa8c27bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)), .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16), .bl firstDelta,
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x0 .x0 8 false, .addSubImm .W64 .ADD .x1 .x1 24 false,
   .bl secondDelta, .ldp .W64 false .x29 .lr (.PostIndex .sp 32), .ret .lr]

def writer (base : BitVec 64) : BitVec 64 := base + placement.delta

def atSite (base : BitVec 64) (site : Fin 10) : BitVec 64 :=
  base + BitVec.ofNat 64 (4 * site.val)

def program (base : BitVec 64) : Program := Program.ofWords base words

def loaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ site : Fin 10, let pc := atSite base site
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[site.val]!

theorem image_decode : words.map decode = instructions.map some := by
  have firstFits : branchDisplacement (branchImmediate firstDelta) = firstDelta := placement.firstFits
  have secondFits : branchDisplacement (branchImmediate secondDelta) = secondDelta := placement.secondFits
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch, firstFits, secondFits]
  rfl

omit placement in
theorem fixed_words : @words fixedPlacement =
    [0xa9be7bfd, 0x910003fd, 0xa90107e0, 0x97ffe68d, 0xa94107e0,
     0x91002000, 0x91006021, 0x97ffe689, 0xa8c27bfd, 0xd65f03c0] := by decide +kernel

theorem call_targets (base : BitVec 64) :
    atSite base 3 + firstDelta = writer base ∧ atSite base 7 + secondDelta = writer base := by
  constructor
  · change base + 12#64 + (placement.delta - 12#64) = base + placement.delta
    rw [BitVec.add_assoc, BitVec.add_comm 12#64, BitVec.sub_add_cancel]
  · change base + 28#64 + (placement.delta - 28#64) = base + placement.delta
    rw [BitVec.add_assoc, BitVec.add_comm 28#64, BitVec.sub_add_cancel]

def fetchedStep (base : BitVec 64) (site : Fin 10) (s t : State) : Prop :=
  s.pc = atSite base site ∧ s.status = .Running ∧
    (program base).fetchMem s.mem s.pc = some instructions[site.val]! ∧
    t = (program base).evalInst instructions[site.val]! s

theorem fetched (base : BitVec 64) (site : Fin 10) (s : State) (image : loaded base s.mem)
    (pc : s.pc = atSite base site) (running : s.status = .Running) :
    fetchedStep base site s ((program base).evalInst instructions[site.val]! s) := by
  refine ⟨pc, running, ?_, rfl⟩
  obtain ⟨aligned, exec, bytes⟩ := image site
  have decodeAt := congrArg (fun is : List (Option Instr) => is[site.val]?) image_decode
  have wi : site.val < words.length := site.isLt
  have ii : site.val < instructions.length := site.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem wi, List.getElem?_eq_getElem ii,
    Option.map_some] at decodeAt
  have decoded : decode words[site.val]! = some instructions[site.val]! := by
    simpa only [getElem!_pos, wi, ii] using Option.some.inj decodeAt
  have hook : (program base).externAt? s.pc = none := rfl
  rw [Program.fetchMem, hook, pc]
  simp only [aligned, exec, bytes, decoded, Option.isSome_none, Bool.not_true, if_false, ne_eq, not_true_eq_false]
  rfl


end Libp2p.MplexHeader.ARM64
