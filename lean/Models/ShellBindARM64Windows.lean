import Arm64.Trusted.ISA.Semantics
import Reference.ShellBind
import Proofs.Baseline

namespace Libp2p.ShellBind.ARM64.Windows
open Arm64

def words : List (BitVec 32) :=
  [0xa9b37bfd,0x910003fd,0xa90153f3,0xa9025bf5,0xa90363f7,0xaa0003f3,
   0xaa0103f4,0xaa0203f5,0xa9007ebf,0xa9017ebf,0xa9027ebf,0xf9403269,
   0xd284e4d7,0xf100113f,0x54000982,0xf9400289,0xd2800040,0xf100193f,
   0x54000041,0xd28002e0,0xaa0003f6,0xf90033e0,0x910183e0,0x97fffda5,
   0xf94033e0,0xf100001f,0x5400074b,0xaa0003f8,0xf1005edf,0x54000121,
   0xaa1803e0,0xd2800521,0xd2800362,0xd2800029,0xf90067e9,0x910323e3,
   0xd2800084,0x9400d450,0xaa1803e0,0xd29fffe1,0xd2820042,0xd2a00809,
   0xf90067e9,0x910323e3,0xd2800084,0x9400d448,0xaa1803e0,0xd29fffe1,
   0xd2820022,0xd2a00809,0xf90067e9,0x910323e3,0xd2800084,0x9400d440,
   0xaa1403e0,0x910103e1,0x910303e2,0x97fffda3,0xaa1803e0,0x910103e1,
   0xf94063e2,0x9400d41d,0x7100001f,0x540002e1,0xd2801009,0xf90063e9,
   0xaa1803e0,0x910103e1,0x910303e2,0x9400d41b,0x7100001f,0x540001e1,
   0x910103e0,0x910303e1,0x910042a2,0x97fffdad,0xf9403269,0xf90006a9,
   0x9101a26a,0x8b090d4a,0xf9000158,0x91000529,0xf9003269,0x14000008,
   0xcb0003f7,0x14000005,0x9400d3ec,0x2a0003f7,0xaa1803e0,0x9400d3f5,
   0xf90002b7,0xd2800000,0xa94363f7,0xa9425bf5,0xa94153f3,0xa8cd7bfd,
   0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-208)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0,
   .stp .W64 .xzr .xzr (.Offset (.gpr 21) 0),
   .stp .W64 .xzr .xzr (.Offset (.gpr 21) 16),
   .stp .W64 .xzr .xzr (.Offset (.gpr 21) 32),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 96),
   .moveWide .W64 .MOVZ (.gpr 23) 10022 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false,
   .bCond .CS (304),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0),
   .moveWide .W64 .MOVZ .x0 2 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false,
   .bCond .NE (8),
   .moveWide .W64 .MOVZ .x0 23 0,
   .logicalShift .W64 .ORR (.gpr 22) .xzr .x0 .LSL 0,
   .str .X64 .x0 (.Offset .sp 96),
   .addSubImm .W64 .ADD .x0 .sp 96 false,
   .bl (-2412),
   .ldr .W64 .X64 false .x0 (.Offset .sp 96),
   .addSubImm .W64 .SUBS .xzr .x0 0 false,
   .bCond .LT (232),
   .logicalShift .W64 .ORR (.gpr 24) .xzr .x0 .LSL 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 22) 23 false,
   .bCond .NE (36),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 24) .LSL 0,
   .moveWide .W64 .MOVZ .x1 41 0,
   .moveWide .W64 .MOVZ (.gpr 2) 27 0,
   .moveWide .W64 .MOVZ (.gpr 9) 1 0,
   .str .X64 (.gpr 9) (.Offset .sp 200),
   .addSubImm .W64 .ADD (.gpr 3) .sp 200 false,
   .moveWide .W64 .MOVZ (.gpr 4) 4 0,
   .bl 217408,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 24) .LSL 0,
   .moveWide .W64 .MOVZ .x1 65535 0,
   .moveWide .W64 .MOVZ (.gpr 2) 4098 0,
   .moveWide .W64 .MOVZ (.gpr 9) 64 16,
   .str .X64 (.gpr 9) (.Offset .sp 200),
   .addSubImm .W64 .ADD (.gpr 3) .sp 200 false,
   .moveWide .W64 .MOVZ (.gpr 4) 4 0,
   .bl 217376,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 24) .LSL 0,
   .moveWide .W64 .MOVZ .x1 65535 0,
   .moveWide .W64 .MOVZ (.gpr 2) 4097 0,
   .moveWide .W64 .MOVZ (.gpr 9) 64 16,
   .str .X64 (.gpr 9) (.Offset .sp 200),
   .addSubImm .W64 .ADD (.gpr 3) .sp 200 false,
   .moveWide .W64 .MOVZ (.gpr 4) 4 0,
   .bl 217344,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 64 false,
   .addSubImm .W64 .ADD (.gpr 2) .sp 192 false,
   .bl (-2420),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 24) .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 64 false,
   .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 192),
   .bl 217204,
   .addSubImm .W32 .SUBS .xzr .x0 0 false,
   .bCond .NE (92),
   .moveWide .W64 .MOVZ (.gpr 9) 128 0,
   .str .X64 (.gpr 9) (.Offset .sp 192),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 24) .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 64 false,
   .addSubImm .W64 .ADD (.gpr 2) .sp 192 false,
   .bl 217196,
   .addSubImm .W32 .SUBS .xzr .x0 0 false,
   .bCond .NE (60),
   .addSubImm .W64 .ADD .x0 .sp 64 false,
   .addSubImm .W64 .ADD .x1 .sp 192 false,
   .addSubImm .W64 .ADD (.gpr 2) (.gpr 21) 16 false,
   .bl (-2380),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 96),
   .str .X64 (.gpr 9) (.Offset (.gpr 21) 8),
   .addSubImm .W64 .ADD (.gpr 10) (.gpr 19) 104 false,
   .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 3,
   .str .X64 (.gpr 24) (.Offset (.gpr 10) 0),
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false,
   .str .X64 (.gpr 9) (.Offset (.gpr 19) 96),
   .b 32,
   .addSubShift .W64 .SUB (.gpr 23) .xzr .x0 .LSL 0,
   .b 20,
   .bl 217008,
   .logicalShift .W32 .ORR (.gpr 23) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 24) .LSL 0,
   .bl 217044,
   .str .X64 (.gpr 23) (.Offset (.gpr 21) 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 208),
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

end Libp2p.ShellBind.ARM64.Windows
