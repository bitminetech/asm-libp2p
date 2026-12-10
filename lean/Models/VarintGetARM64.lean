import Arm64.Trusted.ISA.Semantics

namespace Libp2p.VarintGet.ARM64

open Arm64

def image : List (BitVec 32) :=
  [0xf9400428, 0xf9400021, 0xd2800003, 0xd2800004, 0xd2800005, 0xeb01007f,
   0x54000282, 0x38636806, 0x91000463, 0xf100287f, 0x540000e0, 0x924018c7,
   0x9ac420e7, 0x8b0700a5, 0x91001c84, 0x373ffec6, 0x1400000c, 0x34000166,
   0x121f18c6, 0x710200df, 0x54000061, 0xf100291f, 0x54000080, 0xd2800005,
   0x92800003, 0x14000003, 0xd2800005, 0xd2800003, 0xa9000c45, 0xd2800000,
   0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 8) (.Offset .x1 8),
   .ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x3 0 0,
   .moveWide .W64 .MOVZ (.gpr 4) 0 0,
   .moveWide .W64 .MOVZ (.gpr 5) 0 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x1 .LSL 0,
   .bCond .CS 80,
   .ldr .W32 .B8 false (.gpr 6) (.RegOffset .x0 .x3 .UXTX 0),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .SUBS .xzr .x3 10 false,
   .bCond .EQ 28,
   .logicalImm .W64 .AND (.gpr 7) (.gpr 6) 127,
   .dataProc2 .W64 .LSLV (.gpr 7) (.gpr 7) (.gpr 4),
   .addSubShift .W64 .ADD (.gpr 5) (.gpr 5) (.gpr 7) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 4) (.gpr 4) 7 false,
   .tbz .W32 true (.gpr 6) 7 (-40),
   .b 48,
   .cbz .W32 false (.gpr 6) 44,
   .logicalImm .W32 .AND (.gpr 6) (.gpr 6) 0x000000fe000000fe,
   .addSubImm .W32 .SUBS .xzr (.gpr 6) 128 false,
   .bCond .NE 12,
   .addSubImm .W64 .SUBS .xzr (.gpr 8) 10 false,
   .bCond .EQ 16,
   .moveWide .W64 .MOVZ (.gpr 5) 0 0,
   .moveWide .W64 .MOVN .x3 0 0,
   .b 12,
   .moveWide .W64 .MOVZ (.gpr 5) 0 0,
   .moveWide .W64 .MOVZ .x3 0 0,
   .stp .W64 (.gpr 5) .x3 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem image_decodes : image.map decode = instructions.map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base image [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index : Fin image.length,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = image[index.val]

end Libp2p.VarintGet.ARM64
