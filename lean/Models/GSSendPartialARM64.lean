import Arm64.Trusted.ISA.Semantics
import Reference.GSSendPartial
import Models.HeapFreeARM64Contract

namespace Libp2p.GSSendPartial.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bd7bfd,0x910003fd,0xf9000be0,0xf9000fe1,0xf90013e2,0xd2800003,0xf9401822,0xb4000122,0xf9401c22,0x8b020063,0x91000463,0x91000463,0xd347fc42,0xb5ffffc2,0x91006021,0x17fffff7,0xf9400fe1,0xf9000823,0xd2800142,0xf9000c22,0x94000738,0xf9400fe1,0xf9400422,0xb4000462,0xf9400be3,0x8b020062,0xf94013e3,0xf9401824,0xb4000324,0x39000044,0x91000442,0xf9401c24,0xf102009f,0x540000c3,0xb2790085,0x39000045,0x91000442,0xd347fc84,0x17fffffa,0x39000044,0x91000442,0xf9402024,0x8b040064,0xf9401c25,0xb40000e5,0x39400086,0x39000046,0x91000484,0x91000442,0xd10004a5,0x17fffffa,0x91006021,0x17ffffe7,0xf9400be0,0xf9400fe1,0xf9401423,0xf9000423,0x97ffd45f,0xd2800000,0xa8c37bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .str .X64 .x2 (.Offset .sp 32),
   .moveWide .W64 .MOVZ .x3 0 0,
   .ldr .W64 .X64 false .x2 (.Offset .x1 48),
   .cbz .W64 false .x2 (36),
   .ldr .W64 .X64 false .x2 (.Offset .x1 56),
   .addSubShift .W64 .ADD .x3 .x3 .x2 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .bitfield .W64 .UBFM .x2 .x2 7 63,
   .cbz .W64 true .x2 (-8),
   .addSubImm .W64 .ADD .x1 .x1 24 false,
   .b (-36),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .str .X64 .x3 (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x2 10 0,
   .str .X64 .x2 (.Offset .x1 24),
   .bl (7392),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 8),
   .cbz .W64 false .x2 (140),
   .ldr .W64 .X64 false .x3 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x2 .x3 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .x1 48),
   .cbz .W64 false .x4 (100),
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 56),
   .addSubImm .W64 .SUBS .xzr .x4 128 false,
   .bCond .CC 24,
   .logicalImm .W64 .ORR .x5 .x4 128,
   .str .B8 .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .bitfield .W64 .UBFM .x4 .x4 7 63,
   .b (-24),
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 64),
   .addSubShift .W64 .ADD .x4 .x3 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x1 56),
   .cbz .W64 false .x5 (28),
   .ldr .W32 .B8 false .x6 (.Offset .x4 0),
   .str .B8 .x6 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .b (-24),
   .addSubImm .W64 .ADD .x1 .x1 24 false,
   .b (-100),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .x1 40),
   .str .X64 .x3 (.Offset .x1 8),
   .bl (-44676),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
   .ret .lr]

theorem decode_words : (words).map decode = (instructions).map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base (words) [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin (words).length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words)[i.val]

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin (words).length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some ((instructions)[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words)[i.val] = some ((instructions)[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions).length by exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.GSSendPartial.ARM64
