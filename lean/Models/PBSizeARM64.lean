import Arm64.Trusted.ISA.Semantics

namespace Libp2p.PBSize.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400003, 0xf9400024, 0xd37df063, 0xb27f0063, 0xaa0403e5, 0xd2800046,
   0xf102007f, 0x54000083, 0xd347fc63, 0x910004c6, 0x17fffffc,
   0xf10200bf, 0x54000083, 0xd347fca5, 0x910004c6, 0x17fffffc,
   0xab060084, 0x54000082, 0xf9000044, 0xd2800000, 0xd65f03c0,
   0xd28000a0, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .bitfield .W64 .UBFM .x3 .x3 61 60,
   .logicalImm .W64 .ORR .x3 .x3 2,
   .logicalShift .W64 .ORR .x5 .xzr .x4 .LSL 0,
   .moveWide .W64 .MOVZ .x6 2 0,
   .addSubImm .W64 .SUBS .xzr .x3 128 false,
   .bCond .CC 16,
   .bitfield .W64 .UBFM .x3 .x3 7 63,
   .addSubImm .W64 .ADD .x6 .x6 1 false,
   .b 0xfffffffffffffff0,
   .addSubImm .W64 .SUBS .xzr .x5 128 false,
   .bCond .CC 16,
   .bitfield .W64 .UBFM .x5 .x5 7 63,
   .addSubImm .W64 .ADD .x6 .x6 1 false,
   .b 0xfffffffffffffff0,
   .addSubShift .W64 .ADDS .x4 .x4 .x6 .LSL 0,
   .bCond .CS 16,
   .str .X64 .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 5 0,
   .ret .lr]

def program (base : BitVec 64) : Program := Program.ofWords base words

def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index : Fin 23,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[index.val]!

theorem image_decode : words.map decode = instructions.map some := by
  decide +kernel

end Libp2p.PBSize.ARM64
