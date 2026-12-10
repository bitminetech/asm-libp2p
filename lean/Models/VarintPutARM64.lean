import Arm64.Trusted.ISA.Semantics

namespace Libp2p.VarintPut.ARM64

open Arm64

/-- Candidate A64 instruction words from the Linux linked artifact. The
    word image still requires target-by-target artifact binding before use
    in a verification claim. -/
def image : List (BitVec 32) :=
  [0xf9400002, 0xa900fc3f, 0x91002023, 0xf102005f, 0x540000a3,
   0xb2790040, 0x38001460, 0xd347fc42, 0x17fffffb, 0x38001462,
   0xcb010063, 0xd1002063, 0xf9000023, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .stp .W64 .xzr .xzr (.Offset .x1 8),
   .addSubImm .W64 .ADD .x3 .x1 8 false,
   .addSubImm .W64 .SUBS .xzr .x2 128 false,
   .bCond .CC 20,
   .logicalImm .W64 .ORR .x0 .x2 128,
   .str .B8 .x0 (.PostIndex .x3 1),
   .bitfield .W64 .UBFM .x2 .x2 7 63,
   .b (-20),
   .str .B8 .x2 (.PostIndex .x3 1),
   .addSubShift .W64 .SUB .x3 .x3 .x1 .LSL 0,
   .addSubImm .W64 .SUB .x3 .x3 8 false,
   .str .X64 .x3 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem image_decodes : image.map decode = instructions.map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base image [] noSyscalls

/-- Loader assumption for the executable image, at its mapped address. -/
def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin image.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = image[i.val]

end Libp2p.VarintPut.ARM64
