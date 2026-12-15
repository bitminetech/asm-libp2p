import Arm64.Trusted.ISA.Semantics
import Reference.OnConnected
import Models.HeapFreeARM64Contract

namespace Libp2p.OnConnected.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400844,0x2a0403e5,0xf9428c06,0xeb0600bf,0x54000442,0xd280d206,0xf9428808,0x9b0620a5,0x8b050000,0xf9400006,0xd360fc84,0xb2600084,0xeb0400df,0x54000321,0xf9400407,0x375002e7,0xf9404c05,0xf10b90bf,0x54000248,0xb25f00c6,0xf9000006,0xb27c00e7,0xf9000407,0x910070a7,0xf9004c07,0xf9032c07,0x91028004,0x8b050085,0xd2800383,0xd2800002,0xeb03005f,0x540000e0,0x38626826,0x382268a6,0x91000442,0x17fffffb,0xd2800020,0xd65f03c0,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x4 (.Offset .x2 16),
   .logicalShift .W32 .ORR .x5 .xzr .x4 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x0 1304),
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .CS 136,
   .moveWide .W64 .MOVZ .x6 1680 0,
   .ldr .W64 .X64 false .x8 (.Offset .x0 1296),
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .x8,
   .addSubShift .W64 .ADD .x0 .x0 .x5 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x0 0),
   .bitfield .W64 .UBFM .x4 .x4 32 63,
   .logicalImm .W64 .ORR .x4 .x4 4294967296,
   .addSubShift .W64 .SUBS .xzr .x6 .x4 .LSL 0,
   .bCond .NE 100,
   .ldr .W64 .X64 false .x7 (.Offset .x0 8),
   .tbz .W32 true .x7 10 92,
   .ldr .W64 .X64 false .x5 (.Offset .x0 152),
   .addSubImm .W64 .SUBS .xzr .x5 740 false,
   .bCond .HI 72,
   .logicalImm .W64 .ORR .x6 .x6 8589934592,
   .str .X64 .x6 (.Offset .x0 0),
   .logicalImm .W64 .ORR .x7 .x7 16,
   .str .X64 .x7 (.Offset .x0 8),
   .addSubImm .W64 .ADD .x7 .x5 28 false,
   .str .X64 .x7 (.Offset .x0 152),
   .str .X64 .x7 (.Offset .x0 1624),
   .addSubImm .W64 .ADD .x4 .x0 160 false,
   .addSubShift .W64 .ADD .x5 .x4 .x5 .LSL 0,
   .moveWide .W64 .MOVZ .x3 28 0,
   .moveWide .W64 .MOVZ .x2 0 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0,
   .bCond .EQ 28,
   .ldr .W32 .B8 false .x6 (.RegOffset .x1 .x2 .UXTX 0),
   .str .B8 .x6 (.RegOffset .x5 .x2 .UXTX 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .b (-20),
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr,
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

end Libp2p.OnConnected.ARM64
