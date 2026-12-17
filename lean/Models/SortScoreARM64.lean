import Arm64.Trusted.ISA.Semantics
import Reference.SortScore

namespace Libp2p.SortScore.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xd2800023, 0xeb01007f, 0x540006a2, 0xb8637805, 0xd2801709, 0x9b097ca6, 0x8b0200c6, 0xf94050c6, 0xd2f00009, 0xeb0900df, 0x540000c3, 0xd2fffe09, 0xeb06013f, 0x54000123, 0xcb0603e6, 0x14000008, 0xd2effe09, 0xeb06013f, 0x54000083, 0xd2f00009, 0x8b0900c6, 0x14000002, 0x92800006, 0xaa0303e4, 0xb4000384, 0xd100048a, 0xb86a7807, 0xd2801709, 0x9b097ce7, 0x8b0200e7, 0xf94050e7, 0xd2f00009, 0xeb0900ff, 0x540000c3, 0xd2fffe09, 0xeb07013f, 0x54000123, 0xcb0703e7, 0x14000008, 0xd2effe09, 0xeb07013f, 0x54000083, 0xd2f00009, 0x8b0900e7, 0x14000002, 0xd2800007, 0xeb0600ff, 0x540000a2, 0xb86a7808, 0xb8247808, 0xaa0a03e4, 0x17ffffe5, 0xb8247805, 0x91000463, 0x17ffffcb, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x3 1 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x1 .LSL 0,
   .bCond .CS (212),
   .ldr .W32 .W32 false .x5 (.RegOffset .x0 .x3 .UXTX 2),
   .moveWide .W64 .MOVZ .x9 184 0,
   .dataProc3 .W64 .MADD .x6 .x5 .x9 .xzr,
   .addSubShift .W64 .ADD .x6 .x6 .x2 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x6 160),
   .moveWide .W64 .MOVZ .x9 32768 48,
   .addSubShift .W64 .SUBS .xzr .x6 .x9 .LSL 0,
   .bCond .CC (24),
   .moveWide .W64 .MOVZ .x9 65520 48,
   .addSubShift .W64 .SUBS .xzr .x9 .x6 .LSL 0,
   .bCond .CC (36),
   .addSubShift .W64 .SUB .x6 .xzr .x6 .LSL 0,
   .b (32),
   .moveWide .W64 .MOVZ .x9 32752 48,
   .addSubShift .W64 .SUBS .xzr .x9 .x6 .LSL 0,
   .bCond .CC (16),
   .moveWide .W64 .MOVZ .x9 32768 48,
   .addSubShift .W64 .ADD .x6 .x6 .x9 .LSL 0,
   .b (8),
   .moveWide .W64 .MOVN .x6 0 0,
   .logicalShift .W64 .ORR .x4 .xzr .x3 .LSL 0,
   .cbz .W64 false .x4 (112),
   .addSubImm .W64 .SUB .x10 .x4 1 false,
   .ldr .W32 .W32 false .x7 (.RegOffset .x0 .x10 .UXTX 2),
   .moveWide .W64 .MOVZ .x9 184 0,
   .dataProc3 .W64 .MADD .x7 .x7 .x9 .xzr,
   .addSubShift .W64 .ADD .x7 .x7 .x2 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x7 160),
   .moveWide .W64 .MOVZ .x9 32768 48,
   .addSubShift .W64 .SUBS .xzr .x7 .x9 .LSL 0,
   .bCond .CC (24),
   .moveWide .W64 .MOVZ .x9 65520 48,
   .addSubShift .W64 .SUBS .xzr .x9 .x7 .LSL 0,
   .bCond .CC (36),
   .addSubShift .W64 .SUB .x7 .xzr .x7 .LSL 0,
   .b (32),
   .moveWide .W64 .MOVZ .x9 32752 48,
   .addSubShift .W64 .SUBS .xzr .x9 .x7 .LSL 0,
   .bCond .CC (16),
   .moveWide .W64 .MOVZ .x9 32768 48,
   .addSubShift .W64 .ADD .x7 .x7 .x9 .LSL 0,
   .b (8),
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x6 .LSL 0,
   .bCond .CS (20),
   .ldr .W32 .W32 false .x8 (.RegOffset .x0 .x10 .UXTX 2),
   .str .W32 .x8 (.RegOffset .x0 .x4 .UXTX 2),
   .logicalShift .W64 .ORR .x4 .xzr .x10 .LSL 0,
   .b (-108),
   .str .W32 .x5 (.RegOffset .x0 .x4 .UXTX 2),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .b (-212),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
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

end Libp2p.SortScore.ARM64
