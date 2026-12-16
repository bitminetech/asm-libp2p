import Arm64.Trusted.ISA.Semantics
import Reference.GSSendSub
import Models.HeapFreeARM64Contract

namespace Libp2p.GSSendSub.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9000be0,0xf9000fe1,0xf9401822,0x8b020002,0xf9400842,0x91000443,0x91000463,0xd347fc42,0xb5ffffc2,0xf9402022,0x8b020063,0x8b020063,0xf9402422,0x8b020063,0x8b020063,0xf9401c22,0x91000463,0x91000463,0xd347fc42,0xb5ffffc2,0xf9000823,0xd2800022,0xf9000c22,0x9400322f,0xf9400fe1,0xf9400422,0xb4000782,0xf9400be3,0x8b020062,0xd2800104,0x39000044,0x91000442,0xf9401c24,0xf102009f,0x540000c3,0xb2790085,0x39000045,0x91000442,0xd347fc84,0x17fffffa,0x39000044,0x91000442,0xd2800244,0x39000044,0x91000442,0xf9401824,0x8b040064,0xf9400884,0xf102009f,0x540000c3,0xb2790085,0x39000045,0x91000442,0xd347fc84,0x17fffffa,0x39000044,0x91000442,0xf9401824,0x8b040064,0xf9400885,0x91008084,0xb40000e5,0x39400086,0x39000046,0x91000484,0x91000442,0xd10004a5,0x17fffffa,0xf9402024,0xb40000c4,0xd2800305,0x39000045,0x91000442,0x39000044,0x91000442,0xf9402424,0xb40000c4,0xd2800405,0x39000045,0x91000442,0x39000044,0x91000442,0xaa0303e0,0xf9401423,0xf9000423,0x97ffff3d,0xd2800000,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 48),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x2 16),
   .addSubImm .W64 .ADD .x3 .x2 1 false,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .bitfield .W64 .UBFM .x2 .x2 7 63,
   .cbz .W64 true .x2 (-8),
   .ldr .W64 .X64 false .x2 (.Offset .x1 64),
   .addSubShift .W64 .ADD .x3 .x3 .x2 .LSL 0,
   .addSubShift .W64 .ADD .x3 .x3 .x2 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x1 72),
   .addSubShift .W64 .ADD .x3 .x3 .x2 .LSL 0,
   .addSubShift .W64 .ADD .x3 .x3 .x2 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x1 56),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .bitfield .W64 .UBFM .x2 .x2 7 63,
   .cbz .W64 true .x2 (-8),
   .str .X64 .x3 (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x2 1 0,
   .str .X64 .x2 (.Offset .x1 24),
   .bl (51388),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 8),
   .cbz .W64 false .x2 (240),
   .ldr .W64 .X64 false .x3 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x2 .x3 .x2 .LSL 0,
   .moveWide .W64 .MOVZ .x4 8 0,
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
   .moveWide .W64 .MOVZ .x4 18 0,
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 48),
   .addSubShift .W64 .ADD .x4 .x3 .x4 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x4 16),
   .addSubImm .W64 .SUBS .xzr .x4 128 false,
   .bCond .CC 24,
   .logicalImm .W64 .ORR .x5 .x4 128,
   .str .B8 .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .bitfield .W64 .UBFM .x4 .x4 7 63,
   .b (-24),
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 48),
   .addSubShift .W64 .ADD .x4 .x3 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 16),
   .addSubImm .W64 .ADD .x4 .x4 32 false,
   .cbz .W64 false .x5 (28),
   .ldr .W32 .B8 false .x6 (.Offset .x4 0),
   .str .B8 .x6 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .b (-24),
   .ldr .W64 .X64 false .x4 (.Offset .x1 64),
   .cbz .W64 false .x4 (24),
   .moveWide .W64 .MOVZ .x5 24 0,
   .str .B8 .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 72),
   .cbz .W64 false .x4 (24),
   .moveWide .W64 .MOVZ .x5 32 0,
   .str .B8 .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .logicalShift .W64 .ORR .x0 .xzr .x3 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 40),
   .str .X64 .x3 (.Offset .x1 8),
   .bl (-780),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32),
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

end Libp2p.GSSendSub.ARM64
