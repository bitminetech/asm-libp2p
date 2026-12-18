import Arm64.Trusted.ISA.Semantics
import Reference.ShellFlush
import Proofs.Baseline

namespace Libp2p.ShellFlush.ARM64.Windows
open Arm64

def words : List (BitVec 32) :=
  [0xa9b77bfd,0x910003fd,0xa90153f3,0xa9025bf5,0xa90363f7,0xaa0003f3,
   0xaa0103f4,0xf9400e76,0xb4000796,0xa9402a89,0xf9400a8b,0xcb0a0129,
   0xcb0b0129,0xd2800020,0xf101013f,0x540006c3,0xd2800015,0xd2800017,
   0xf9400260,0x91008261,0x8b150021,0xcb1502c2,0x52800003,0x9400d55c,
   0x93407c00,0xb100041f,0x54000081,0x9400d52b,0x2a0003e0,0xcb0003e0,
   0x9284e650,0xeb10001f,0x540000e0,0xb40000c0,0xeb16001f,0x54000328,
   0x8b0002b5,0xeb1602bf,0x54fffd81,0xb40003b5,0x910183e0,0xd2800029,
   0xa9007c09,0xa9015416,0xcb1502d6,0xa902581f,0xaa0003e1,0x91008262,
   0x9400001c,0xf9000e76,0xaa1403e0,0xd28000a1,0xf9400662,0xaa1503e3,
   0xa9060be1,0xf9003be3,0x910183e1,0x97ffff8f,0xb4000157,0x14000003,
   0xcb0003f7,0xb5fffeb5,0xaa1303e0,0xaa1403e1,0xaa1703e2,0xf90033e2,
   0x910183e2,0x97ffff9d,0xd2800000,0xa94363f7,0xa9425bf5,0xa94153f3,
   0xa8c97bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-144)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 24),
   .cbz .W64 false (.gpr 22) (240),
   .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0),
   .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 16),
   .addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0,
   .moveWide .W64 .MOVZ .x0 1 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 64 false,
   .bCond .CC (216),
   .moveWide .W64 .MOVZ (.gpr 21) 0 0,
   .moveWide .W64 .MOVZ (.gpr 23) 0 0,
   .ldr .W64 .X64 false .x0 (.Offset (.gpr 19) 0),
   .addSubImm .W64 .ADD .x1 (.gpr 19) 32 false,
   .addSubShift .W64 .ADD .x1 .x1 (.gpr 21) .LSL 0,
   .addSubShift .W64 .SUB (.gpr 2) (.gpr 22) (.gpr 21) .LSL 0,
   .moveWide .W32 .MOVZ (.gpr 3) 0 0,
   .bl 218480,
   .bitfield .W64 .SBFM .x0 .x0 0 31,
   .addSubImm .W64 .ADDS .xzr .x0 1 false,
   .bCond .NE (16),
   .bl 218284,
   .logicalShift .W32 .ORR .x0 .xzr .x0 .LSL 0,
   .addSubShift .W64 .SUB .x0 .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVN (.gpr 16) 10034 0,
   .addSubShift .W64 .SUBS .xzr .x0 (.gpr 16) .LSL 0,
   .bCond .EQ (28),
   .cbz .W64 false .x0 (24),
   .addSubShift .W64 .SUBS .xzr .x0 (.gpr 22) .LSL 0,
   .bCond .HI (100),
   .addSubShift .W64 .ADD (.gpr 21) (.gpr 21) .x0 .LSL 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0,
   .bCond .NE (-80),
   .cbz .W64 false (.gpr 21) (116),
   .addSubImm .W64 .ADD .x0 .sp 96 false,
   .moveWide .W64 .MOVZ (.gpr 9) 1 0,
   .stp .W64 (.gpr 9) .xzr (.Offset .x0 0),
   .stp .W64 (.gpr 22) (.gpr 21) (.Offset .x0 16),
   .addSubShift .W64 .SUB (.gpr 22) (.gpr 22) (.gpr 21) .LSL 0,
   .stp .W64 .xzr (.gpr 22) (.Offset .x0 32),
   .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD (.gpr 2) (.gpr 19) 32 false,
   .bl 112,
   .str .X64 (.gpr 22) (.Offset (.gpr 19) 24),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0,
   .moveWide .W64 .MOVZ .x1 5 0,
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 8),
   .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 21) .LSL 0,
   .stp .W64 .x1 (.gpr 2) (.Offset .sp 96),
   .str .X64 (.gpr 3) (.Offset .sp 112),
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .bl (-452),
   .cbz .W64 false (.gpr 23) (40),
   .b 12,
   .addSubShift .W64 .SUB (.gpr 23) .xzr .x0 .LSL 0,
   .cbz .W64 true (.gpr 21) (-44),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0,
   .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0,
   .str .X64 (.gpr 2) (.Offset .sp 96),
   .addSubImm .W64 .ADD (.gpr 2) .sp 96 false,
   .bl (-396),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 144),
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

end Libp2p.ShellFlush.ARM64.Windows
