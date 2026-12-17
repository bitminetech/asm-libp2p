import Arm64.Trusted.ISA.Semantics
import Reference.Candidates

namespace Libp2p.Candidates.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xd2800004, 0xd2800005, 0xf9400046, 0xeb06009f, 0x54000942, 0xb9400406, 0xf10004df, 0x54000841, 0xf9402406, 0x927f00c7, 0xb40007e7, 0xf9402807, 0x92800009, 0xeb0900ff, 0x54000760, 0xf9400847, 0x927700e7, 0xb4000067, 0x924000c6, 0xb40006c6, 0xf9400026, 0xf9400847, 0xb24000e7, 0x92401ce7, 0x8a0700c9, 0xeb07013f, 0x540005e1, 0xf9400c47, 0x92401ce9, 0x8a0900c9, 0xb5000569, 0x927800e7, 0xb40000a7, 0xf9400826, 0xf9401447, 0xeb0600ff, 0x540004a3, 0xf9405006, 0xd2f00009, 0xeb0900df, 0x540000c3, 0xd2fffe09, 0xeb06013f, 0x54000123, 0xcb0603e6, 0x14000008, 0xd2effe09, 0xeb06013f, 0x54000083, 0xd2f00009, 0x8b0900c6, 0x14000002, 0x92800006, 0xf9401047, 0xd2f00009, 0xeb0900ff, 0x540000c3, 0xd2fffe09, 0xeb07013f, 0x54000123, 0xcb0703e7, 0x14000008, 0xd2effe09, 0xeb07013f, 0x54000083, 0xd2f00009, 0x8b0900e7, 0x14000002, 0xd2800007, 0xeb0700df, 0x54000063, 0xb8257864, 0x910004a5, 0x91000484, 0x9102e000, 0xf9400446, 0x8b060021, 0x17ffffb5, 0xf9000045, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ .x4 0 0,
   .moveWide .W64 .MOVZ .x5 0 0,
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .addSubShift .W64 .SUBS .xzr .x4 .x6 .LSL 0,
   .bCond .CS (296),
   .ldr .W32 .W32 false .x6 (.Offset .x0 4),
   .addSubImm .W64 .SUBS .xzr .x6 1 false,
   .bCond .NE (264),
   .ldr .W64 .X64 false .x6 (.Offset .x0 72),
   .logicalImm .W64 .AND .x7 .x6 2,
   .cbz .W64 false .x7 (252),
   .ldr .W64 .X64 false .x7 (.Offset .x0 80),
   .moveWide .W64 .MOVN .x9 0 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x9 .LSL 0,
   .bCond .EQ (236),
   .ldr .W64 .X64 false .x7 (.Offset .x2 16),
   .logicalImm .W64 .AND .x7 .x7 512,
   .cbz .W64 false .x7 (12),
   .logicalImm .W64 .AND .x6 .x6 1,
   .cbz .W64 false .x6 (216),
   .ldr .W64 .X64 false .x6 (.Offset .x1 0),
   .ldr .W64 .X64 false .x7 (.Offset .x2 16),
   .logicalImm .W64 .ORR .x7 .x7 1,
   .logicalImm .W64 .AND .x7 .x7 255,
   .logicalShift .W64 .AND .x9 .x6 .x7 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x9 .x7 .LSL 0,
   .bCond .NE (188),
   .ldr .W64 .X64 false .x7 (.Offset .x2 24),
   .logicalImm .W64 .AND .x9 .x7 255,
   .logicalShift .W64 .AND .x9 .x6 .x9 .LSL 0,
   .cbz .W64 true .x9 (172),
   .logicalImm .W64 .AND .x7 .x7 256,
   .cbz .W64 false .x7 (20),
   .ldr .W64 .X64 false .x6 (.Offset .x1 16),
   .ldr .W64 .X64 false .x7 (.Offset .x2 40),
   .addSubShift .W64 .SUBS .xzr .x7 .x6 .LSL 0,
   .bCond .CC (148),
   .ldr .W64 .X64 false .x6 (.Offset .x0 160),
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
   .ldr .W64 .X64 false .x7 (.Offset .x2 32),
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
   .addSubShift .W64 .SUBS .xzr .x6 .x7 .LSL 0,
   .bCond .CC (12),
   .str .W32 .x4 (.RegOffset .x3 .x5 .UXTX 2),
   .addSubImm .W64 .ADD .x5 .x5 1 false,
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .addSubImm .W64 .ADD .x0 .x0 184 false,
   .ldr .W64 .X64 false .x6 (.Offset .x2 8),
   .addSubShift .W64 .ADD .x1 .x1 .x6 .LSL 0,
   .b (-300),
   .str .X64 .x5 (.Offset .x2 0),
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

end Libp2p.Candidates.ARM64
