import Arm64.Trusted.ISA.Semantics
import Reference.CtlExtensions

namespace Libp2p.CtlExtensions.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400822, 0x927c0442, 0xf100005f, 0x54000c41, 0xd2800002, 0xf9400026, 0x8b060000, 0xf9400428, 0xd2800003, 0xd2800009, 0xf100011f, 0x540008a0, 0xd2800004, 0xd2800005, 0xeb08007f, 0x540007e2, 0x38636806, 0x91000463, 0xf100fc9f, 0x54000120, 0x910000c7, 0x924018e7, 0x9ac420e7, 0x8b0700a5, 0xf10200df, 0x540000a3, 0x91001c84, 0x17fffff3, 0xf10000df, 0x54000621, 0xf100013f, 0x54000421, 0xf10020bf, 0x540005a3, 0x910000a9, 0x910000a6, 0x924008c6, 0xf10000df, 0x54fffcc0, 0xf10008df, 0x54fffc80, 0xf10004df, 0x54000100, 0xf10014df, 0x54000441, 0xcb030108, 0xf100111f, 0x540003e3, 0xd2800408, 0x14000005, 0xcb030108, 0xf100211f, 0x54000343, 0xd2800808, 0xd2800005, 0xd2800004, 0x38636806, 0x9ac420c6, 0x8b0600a5, 0x91000463, 0x91002084, 0xeb08009f, 0x54ffff41, 0x1400000b, 0x91000126, 0x924008c6, 0xf10000df, 0x540000e0, 0xcb030108, 0xeb05011f, 0x54000103, 0x91000064, 0x8b050063, 0x14000003, 0x910000a4, 0xd2800005, 0xd2800028, 0x14000008, 0x92800008, 0x14000002, 0xd2800008, 0xd2800009, 0xd2800004, 0xd2800005, 0xd2800003, 0xf100051f, 0x540000e1, 0xf101413f, 0x54000041, 0x91000082, 0xf9400428, 0xd2800009, 0x17ffffb0, 0xf9400826, 0xf100005f, 0x54000040, 0xb27a00c6, 0xb27b00c6, 0xf9000826, 0xd2800000, 0xd65f03c0, 0x91008020, 0x91006021]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x1 16),
   .logicalImm .W64 .AND .x2 .x2 48,
   .addSubImm .W64 .SUBS .xzr .x2 0 false,
   .bCond .NE (392),
   .moveWide .W64 .MOVZ .x2 0 0,
   .ldr .W64 .X64 false .x6 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x0 .x0 .x6 .LSL 0,
   .ldr .W64 .X64 false .x8 (.Offset .x1 8),
   .moveWide .W64 .MOVZ .x3 0 0,
   .moveWide .W64 .MOVZ .x9 0 0,
   .addSubImm .W64 .SUBS .xzr .x8 0 false,
   .bCond .EQ (276),
   .moveWide .W64 .MOVZ .x4 0 0,
   .moveWide .W64 .MOVZ .x5 0 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x8 .LSL 0,
   .bCond .CS (252),
   .ldr .W32 .B8 false .x6 (.RegOffset .x0 .x3 .UXTX 0),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .SUBS .xzr .x4 63 false,
   .bCond .EQ (36),
   .addSubImm .W64 .ADD .x7 .x6 0 false,
   .logicalImm .W64 .AND .x7 .x7 127,
   .dataProc2 .W64 .LSLV .x7 .x7 .x4,
   .addSubShift .W64 .ADD .x5 .x5 .x7 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x6 128 false,
   .bCond .CC (20),
   .addSubImm .W64 .ADD .x4 .x4 7 false,
   .b (-52),
   .addSubImm .W64 .SUBS .xzr .x6 0 false,
   .bCond .NE (196),
   .addSubImm .W64 .SUBS .xzr .x9 0 false,
   .bCond .NE (132),
   .addSubImm .W64 .SUBS .xzr .x5 8 false,
   .bCond .CC (180),
   .addSubImm .W64 .ADD .x9 .x5 0 false,
   .addSubImm .W64 .ADD .x6 .x5 0 false,
   .logicalImm .W64 .AND .x6 .x6 7,
   .addSubImm .W64 .SUBS .xzr .x6 0 false,
   .bCond .EQ (-104),
   .addSubImm .W64 .SUBS .xzr .x6 2 false,
   .bCond .EQ (-112),
   .addSubImm .W64 .SUBS .xzr .x6 1 false,
   .bCond .EQ (32),
   .addSubImm .W64 .SUBS .xzr .x6 5 false,
   .bCond .NE (136),
   .addSubShift .W64 .SUB .x8 .x8 .x3 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x8 4 false,
   .bCond .CC (124),
   .moveWide .W64 .MOVZ .x8 32 0,
   .b (20),
   .addSubShift .W64 .SUB .x8 .x8 .x3 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x8 8 false,
   .bCond .CC (104),
   .moveWide .W64 .MOVZ .x8 64 0,
   .moveWide .W64 .MOVZ .x5 0 0,
   .moveWide .W64 .MOVZ .x4 0 0,
   .ldr .W32 .B8 false .x6 (.RegOffset .x0 .x3 .UXTX 0),
   .dataProc2 .W64 .LSLV .x6 .x6 .x4,
   .addSubShift .W64 .ADD .x5 .x5 .x6 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .ADD .x4 .x4 8 false,
   .addSubShift .W64 .SUBS .xzr .x4 .x8 .LSL 0,
   .bCond .NE (-24),
   .b (44),
   .addSubImm .W64 .ADD .x6 .x9 0 false,
   .logicalImm .W64 .AND .x6 .x6 7,
   .addSubImm .W64 .SUBS .xzr .x6 0 false,
   .bCond .EQ (28),
   .addSubShift .W64 .SUB .x8 .x8 .x3 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x8 .x5 .LSL 0,
   .bCond .CC (32),
   .addSubImm .W64 .ADD .x4 .x3 0 false,
   .addSubShift .W64 .ADD .x3 .x3 .x5 .LSL 0,
   .b (12),
   .addSubImm .W64 .ADD .x4 .x5 0 false,
   .moveWide .W64 .MOVZ .x5 0 0,
   .moveWide .W64 .MOVZ .x8 1 0,
   .b (32),
   .moveWide .W64 .MOVN .x8 0 0,
   .b (8),
   .moveWide .W64 .MOVZ .x8 0 0,
   .moveWide .W64 .MOVZ .x9 0 0,
   .moveWide .W64 .MOVZ .x4 0 0,
   .moveWide .W64 .MOVZ .x5 0 0,
   .moveWide .W64 .MOVZ .x3 0 0,
   .addSubImm .W64 .SUBS .xzr .x8 1 false,
   .bCond .NE (28),
   .addSubImm .W64 .SUBS .xzr .x9 80 false,
   .bCond .NE (8),
   .addSubImm .W64 .ADD .x2 .x4 0 false,
   .ldr .W64 .X64 false .x8 (.Offset .x1 8),
   .moveWide .W64 .MOVZ .x9 0 0,
   .b (-320),
   .ldr .W64 .X64 false .x6 (.Offset .x1 16),
   .addSubImm .W64 .SUBS .xzr .x2 0 false,
   .bCond .EQ (8),
   .logicalImm .W64 .ORR .x6 .x6 64,
   .logicalImm .W64 .ORR .x6 .x6 32,
   .str .X64 .x6 (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .addSubImm .W64 .ADD .x0 .x1 32 false,
   .addSubImm .W64 .ADD .x1 .x1 24 false]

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

end Libp2p.CtlExtensions.ARM64
