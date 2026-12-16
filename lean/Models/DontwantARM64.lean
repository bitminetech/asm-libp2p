import Arm64.Trusted.ISA.Semantics
import Reference.Dontwant

namespace Libp2p.Dontwant.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9424c0c,0xf9400044,0x9b0c7c84,0xf942e403,0xd280060d,0x9b0d0c83,0x8b030003,0xf9400445,0xaa0103e6,0xf943100e,0xf942500f,0xb40002cc,0xf9400468,0xeb05011f,0x54000201,0xf9400068,0xcb0801c8,0xeb0f011f,0x54000182,0xd2800009,0xeb05013f,0x540001c0,0x8b0900ca,0x8b09006b,0x3940014a,0x3940416b,0xeb0b015f,0x54000061,0x91000529,0x17fffff7,0x9100c063,0xd100058c,0x17ffffeb,0xd2800007,0x14000002,0xd2800027,0xf9000047,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x12 (.Offset .x0 1176),
   .ldr .W64 .X64 false .x4 (.Offset .x2 0),
   .dataProc3 .W64 .MADD .x4 .x4 .x12 .xzr,
   .ldr .W64 .X64 false .x3 (.Offset .x0 1480),
   .moveWide .W64 .MOVZ .x13 48 0,
   .dataProc3 .W64 .MADD .x3 .x4 .x13 .x3,
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x2 8),
   .logicalShift .W64 .ORR .x6 .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false .x14 (.Offset .x0 1568),
   .ldr .W64 .X64 false .x15 (.Offset .x0 1184),
   .cbz .W64 false .x12 (88),
   .ldr .W64 .X64 false .x8 (.Offset .x3 8),
   .addSubShift .W64 .SUBS .xzr .x8 .x5 .LSL 0,
   .bCond .NE 64,
   .ldr .W64 .X64 false .x8 (.Offset .x3 0),
   .addSubShift .W64 .SUB .x8 .x14 .x8 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x8 .x15 .LSL 0,
   .bCond .CS 48,
   .moveWide .W64 .MOVZ .x9 0 0,
   .addSubShift .W64 .SUBS .xzr .x9 .x5 .LSL 0,
   .bCond .EQ 56,
   .addSubShift .W64 .ADD .x10 .x6 .x9 .LSL 0,
   .addSubShift .W64 .ADD .x11 .x3 .x9 .LSL 0,
   .ldr .W32 .B8 false .x10 (.Offset .x10 0),
   .ldr .W32 .B8 false .x11 (.Offset .x11 16),
   .addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0,
   .bCond .NE 12,
   .addSubImm .W64 .ADD .x9 .x9 1 false,
   .b (-36),
   .addSubImm .W64 .ADD .x3 .x3 48 false,
   .addSubImm .W64 .SUB .x12 .x12 1 false,
   .b (-84),
   .moveWide .W64 .MOVZ .x7 0 0,
   .b (8),
   .moveWide .W64 .MOVZ .x7 1 0,
   .str .X64 .x7 (.Offset .x2 0),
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

end Libp2p.Dontwant.ARM64
