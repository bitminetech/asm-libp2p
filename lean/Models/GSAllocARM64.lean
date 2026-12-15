import Arm64.Trusted.ISA.Semantics
import Reference.GSAlloc
import Models.HeapFreeARM64Contract

namespace Libp2p.GSAlloc.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xaa0103e2,0xf9400421,0xd28000c3,0xd2800804,0x9119a005,0xf942e006,0xeb06009f,0x54000728,0xd100a087,0xeb0100ff,0x540000a2,0x91000463,0x8b040084,0x910020a5,0x17fffff8,0xaa0403e1,0xf94000a7,0xb10004ff,0x540000e1,0xeb06009f,0x54000580,0x91000463,0x8b040084,0x910020a5,0x17fffff8,0xf942dc08,0x8b070108,0x91004109,0xf9000049,0x8b080008,0xf9400509,0xf90000a9,0xb100053f,0x540000a0,0xcb070129,0x8b090109,0x9280000a,0xf900092a,0xf9400449,0x9280000a,0xf900090a,0xf9000d09,0xf900111f,0xeb01009f,0x540001c0,0xd1000463,0xd341fc84,0xd10020a5,0x8b0400e9,0xf90000a9,0x8b040109,0xd2c0002a,0x8b03014a,0xf900012a,0x9280000a,0xf900052a,0xf900092a,0x17fffff2,0xf9000103,0xf943dc09,0x8b040129,0xf903dc09,0xd2800000,0xd65f03c0,0xf900005f,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false .x1 (.Offset .x1 8),
   .moveWide .W64 .MOVZ .x3 6 0,
   .moveWide .W64 .MOVZ .x4 64 0,
   .addSubImm .W64 .ADD .x5 .x0 1640 false,
   .ldr .W64 .X64 false .x6 (.Offset .x0 1472),
   .addSubShift .W64 .SUBS .xzr .x4 .x6 .LSL 0,
   .bCond .HI 228,
   .addSubImm .W64 .SUB .x7 .x4 40 false,
   .addSubShift .W64 .SUBS .xzr .x7 .x1 .LSL 0,
   .bCond .CS 20,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubShift .W64 .ADD .x4 .x4 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x5 .x5 8 false,
   .b (-32),
   .logicalShift .W64 .ORR .x1 .xzr .x4 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x5 0),
   .addSubImm .W64 .ADDS .xzr .x7 1 false,
   .bCond .NE 28,
   .addSubShift .W64 .SUBS .xzr .x4 .x6 .LSL 0,
   .bCond .EQ 176,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubShift .W64 .ADD .x4 .x4 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x5 .x5 8 false,
   .b (-32),
   .ldr .W64 .X64 false .x8 (.Offset .x0 1464),
   .addSubShift .W64 .ADD .x8 .x8 .x7 .LSL 0,
   .addSubImm .W64 .ADD .x9 .x8 16 false,
   .str .X64 .x9 (.Offset .x2 0),
   .addSubShift .W64 .ADD .x8 .x0 .x8 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x8 8),
   .str .X64 .x9 (.Offset .x5 0),
   .addSubImm .W64 .ADDS .xzr .x9 1 false,
   .bCond .EQ 20,
   .addSubShift .W64 .SUB .x9 .x9 .x7 .LSL 0,
   .addSubShift .W64 .ADD .x9 .x8 .x9 .LSL 0,
   .moveWide .W64 .MOVN .x10 0 0,
   .str .X64 .x10 (.Offset .x9 16),
   .ldr .W64 .X64 false .x9 (.Offset .x2 8),
   .moveWide .W64 .MOVN .x10 0 0,
   .str .X64 .x10 (.Offset .x8 16),
   .str .X64 .x9 (.Offset .x8 24),
   .str .X64 .xzr (.Offset .x8 32),
   .addSubShift .W64 .SUBS .xzr .x4 .x1 .LSL 0,
   .bCond .EQ 56,
   .addSubImm .W64 .SUB .x3 .x3 1 false,
   .bitfield .W64 .UBFM .x4 .x4 1 63,
   .addSubImm .W64 .SUB .x5 .x5 8 false,
   .addSubShift .W64 .ADD .x9 .x7 .x4 .LSL 0,
   .str .X64 .x9 (.Offset .x5 0),
   .addSubShift .W64 .ADD .x9 .x8 .x4 .LSL 0,
   .moveWide .W64 .MOVZ .x10 1 32,
   .addSubShift .W64 .ADD .x10 .x10 .x3 .LSL 0,
   .str .X64 .x10 (.Offset .x9 0),
   .moveWide .W64 .MOVN .x10 0 0,
   .str .X64 .x10 (.Offset .x9 8),
   .str .X64 .x10 (.Offset .x9 16),
   .b (-56),
   .str .X64 .x3 (.Offset .x8 0),
   .ldr .W64 .X64 false .x9 (.Offset .x0 1976),
   .addSubShift .W64 .ADD .x9 .x9 .x4 .LSL 0,
   .str .X64 .x9 (.Offset .x0 1976),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .str .X64 .xzr (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.GSAlloc.ARM64
