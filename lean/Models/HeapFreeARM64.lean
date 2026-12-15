import Arm64.Trusted.ISA.Semantics
import Reference.HeapFree
import Requirements.HeapFree

namespace Libp2p.HeapFree.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400023,0xb40006c3,0xf942dc02,0xcb020063,0xd1004063,0x8b020002,
   0x8b030049,0xf9400126,0xd2800024,0x9ac62084,0xf943dc0a,0xcb04014a,
   0xf903dc0a,0xf942e005,0x9118e007,0x8b060ce7,0xd2c0002c,0x8b06018d,
   0xeb05009f,0x54000320,0xca040068,0x8b080049,0xf940012a,0xeb0d015f,
   0x54000281,0xf940052a,0xf940092b,0xf9000126,0xb100057f,0x54000080,
   0x8b0b0049,0xf900052a,0x14000002,0xf90000ea,0xb100055f,0x54000060,
   0x8b0a0049,0xf900092b,0xeb03011f,0x9a833103,0x8b040084,0x910004c6,
   0x910020e7,0x17ffffe6,0x8b030049,0xf94000ea,0xf900012d,0xf900052a,
   0x9280000b,0xf900092b,0xb100055f,0x54000060,0x8b0a0049,0xf9000923,
   0xf90000e3,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .cbz .W64 false .x3 216,
   .ldr .W64 .X64 false .x2 (.Offset .x0 1464),
   .addSubShift .W64 .SUB .x3 .x3 .x2 .LSL 0,
   .addSubImm .W64 .SUB .x3 .x3 16 false,
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .addSubShift .W64 .ADD .x9 .x2 .x3 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x9 0),
   .moveWide .W64 .MOVZ .x4 1 0,
   .dataProc2 .W64 .LSLV .x4 .x4 .x6,
   .ldr .W64 .X64 false .x10 (.Offset .x0 1976),
   .addSubShift .W64 .SUB .x10 .x10 .x4 .LSL 0,
   .str .X64 .x10 (.Offset .x0 1976),
   .ldr .W64 .X64 false .x5 (.Offset .x0 1472),
   .addSubImm .W64 .ADD .x7 .x0 1592 false,
   .addSubShift .W64 .ADD .x7 .x7 .x6 .LSL 3,
   .moveWide .W64 .MOVZ .x12 1 32,
   .addSubShift .W64 .ADD .x13 .x12 .x6 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .EQ 100,
   .logicalShift .W64 .EOR .x8 .x3 .x4 .LSL 0,
   .addSubShift .W64 .ADD .x9 .x2 .x8 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x9 0),
   .addSubShift .W64 .SUBS .xzr .x10 .x13 .LSL 0,
   .bCond .NE 80,
   .ldr .W64 .X64 false .x10 (.Offset .x9 8),
   .ldr .W64 .X64 false .x11 (.Offset .x9 16),
   .str .X64 .x6 (.Offset .x9 0),
   .addSubImm .W64 .ADDS .xzr .x11 1 false,
   .bCond .EQ 16,
   .addSubShift .W64 .ADD .x9 .x2 .x11 .LSL 0,
   .str .X64 .x10 (.Offset .x9 8),
   .b (8),
   .str .X64 .x10 (.Offset .x7 0),
   .addSubImm .W64 .ADDS .xzr .x10 1 false,
   .bCond .EQ 12,
   .addSubShift .W64 .ADD .x9 .x2 .x10 .LSL 0,
   .str .X64 .x11 (.Offset .x9 16),
   .addSubShift .W64 .SUBS .xzr .x8 .x3 .LSL 0,
   .condSelect .W64 .CSEL .x3 .x8 .x3 .CC,
   .addSubShift .W64 .ADD .x4 .x4 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x6 .x6 1 false,
   .addSubImm .W64 .ADD .x7 .x7 8 false,
   .b (-104),
   .addSubShift .W64 .ADD .x9 .x2 .x3 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x7 0),
   .str .X64 .x13 (.Offset .x9 0),
   .str .X64 .x10 (.Offset .x9 8),
   .moveWide .W64 .MOVN .x11 0 0,
   .str .X64 .x11 (.Offset .x9 16),
   .addSubImm .W64 .ADDS .xzr .x10 1 false,
   .bCond .EQ 12,
   .addSubShift .W64 .ADD .x9 .x2 .x10 .LSL 0,
   .str .X64 .x3 (.Offset .x9 16),
   .str .X64 .x3 (.Offset .x7 0),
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

end Libp2p.HeapFree.ARM64
