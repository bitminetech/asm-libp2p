import Arm64.Trusted.ISA.Semantics
import Reference.CtlPrune
import Models.HeapFreeARM64Contract

namespace Libp2p.CtlPrune.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b87bfd,0x910003fd,0xf9000be1,0xf9000fe2,0xf90013e3,0xf9400024,0x8b040004,0xf90017e4,0xf9400425,0xf9001be5,0xf9001fff,0x92800006,0xf90023e6,0xf9400c26,0xf90027e6,0xf94017e4,0xf9401be5,0x927df080,0x92400886,0xf9002be6,0xf9002fe5,0x910143e1,0x97ffd11a,0xf9402be4,0xf100049f,0x54000401,0xf94017e4,0xf9401be5,0xf9403fe6,0x8b060087,0xf90017e7,0xcb0600a5,0xf9001be5,0xf9402fe5,0xf94033e6,0xf94037e7,0xf10004bf,0x54000101,0xf10008df,0x54fffd01,0x8b070087,0xf9001fe7,0xf9403be7,0xf90023e7,0x17ffffe3,0xf1000cbf,0x54fffc21,0xb5fffc06,0xd280a8c8,0xd37ae508,0xeb0800ff,0x54000043,0xaa0803e7,0xd2807d08,0x9b087ce7,0xf90027e7,0x17ffffd7,0xf94023e4,0xf104049f,0x54000562,0xf9401fe5,0xf9400be6,0xf94008c6,0xf9400fe1,0xf94013e0,0xb40004a6,0xf9400027,0xb40001c7,0xf9400827,0xeb0400ff,0x54000161,0x91008022,0xd2800003,0xeb04007f,0x54000160,0x386368a7,0x38636848,0xeb0800ff,0x54000061,0x91000463,0x17fffff9,0x91010000,0x91072021,0xd10004c6,0x17ffffed,0xf90013e0,0xf9400004,0x927f0084,0xb40000a4,0xf9400be2,0x91008042,0x91002043,0x97ffbe30,0xf94013e0,0xf9400be1,0xf9401021,0xf94027e2,0x8b020021,0xf9400802,0xeb01005f,0x54000042,0xf9000801,0xd2800000,0xa8c87bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .W64 .x1 (.Offset .sp 16),
   .str .W64 .x2 (.Offset .sp 24),
   .str .W64 .x3 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .str .W64 .x4 (.Offset .sp 40),
   .ldr .W64 .X64 false .x5 (.Offset .x1 8),
   .str .W64 .x5 (.Offset .sp 48),
   .str .W64 .xzr (.Offset .sp 56),
   .moveWide .W64 .MOVN .x6 0 0,
   .str .W64 .x6 (.Offset .sp 64),
   .ldr .W64 .X64 false .x6 (.Offset .x1 24),
   .str .W64 .x6 (.Offset .sp 72),
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .ldr .W64 .X64 false .x5 (.Offset .sp 48),
   .logicalImm .W64 .AND .x0 .x4 18446744073709551608,
   .logicalImm .W64 .AND .x6 .x4 7,
   .str .W64 .x6 (.Offset .sp 80),
   .str .W64 .x5 (.Offset .sp 88),
   .addSubImm .W64 .ADD .x1 .sp 80 false,
   .bl (-48024),
   .ldr .W64 .X64 false .x4 (.Offset .sp 80),
   .addSubImm .W64 .SUBS .xzr .x4 1 false,
   .bCond .NE (128),
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .ldr .W64 .X64 false .x5 (.Offset .sp 48),
   .ldr .W64 .X64 false .x6 (.Offset .sp 120),
   .addSubShift .W64 .ADD .x7 .x4 .x6 .LSL 0,
   .str .W64 .x7 (.Offset .sp 40),
   .addSubShift .W64 .SUB .x5 .x5 .x6 .LSL 0,
   .str .W64 .x5 (.Offset .sp 48),
   .ldr .W64 .X64 false .x5 (.Offset .sp 88),
   .ldr .W64 .X64 false .x6 (.Offset .sp 96),
   .ldr .W64 .X64 false .x7 (.Offset .sp 104),
   .addSubImm .W64 .SUBS .xzr .x5 1 false,
   .bCond .NE (32),
   .addSubImm .W64 .SUBS .xzr .x6 2 false,
   .bCond .NE (-96),
   .addSubShift .W64 .ADD .x7 .x4 .x7 .LSL 0,
   .str .W64 .x7 (.Offset .sp 56),
   .ldr .W64 .X64 false .x7 (.Offset .sp 112),
   .str .W64 .x7 (.Offset .sp 64),
   .b (-116),
   .addSubImm .W64 .SUBS .xzr .x5 3 false,
   .bCond .NE (-124),
   .cbz .W64 true .x6 (-128),
   .moveWide .W64 .MOVZ .x8 1350 0,
   .bitfield .W64 .UBFM .x8 .x8 58 57,
   .addSubShift .W64 .SUBS .xzr .x7 .x8 .LSL 0,
   .bCond .CC (8),
   .logicalShift .W64 .ORR .x7 .xzr .x8 .LSL 0,
   .moveWide .W64 .MOVZ .x8 1000 0,
   .dataProc3 .W64 .MADD .x7 .x7 .x8 .xzr,
   .str .W64 .x7 (.Offset .sp 72),
   .b (-164),
   .ldr .W64 .X64 false .x4 (.Offset .sp 64),
   .addSubImm .W64 .SUBS .xzr .x4 257 false,
   .bCond .CS (172),
   .ldr .W64 .X64 false .x5 (.Offset .sp 56),
   .ldr .W64 .X64 false .x6 (.Offset .sp 16),
   .ldr .W64 .X64 false .x6 (.Offset .x6 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x0 (.Offset .sp 32),
   .cbz .W64 false .x6 (148),
   .ldr .W64 .X64 false .x7 (.Offset .x1 0),
   .cbz .W64 false .x7 (56),
   .ldr .W64 .X64 false .x7 (.Offset .x1 16),
   .addSubShift .W64 .SUBS .xzr .x7 .x4 .LSL 0,
   .bCond .NE (44),
   .addSubImm .W64 .ADD .x2 .x1 32 false,
   .moveWide .W64 .MOVZ .x3 0 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .EQ (44),
   .ldr .W32 .B8 false .x7 (.RegOffset .x5 .x3 .UXTX 0),
   .ldr .W32 .B8 false .x8 (.RegOffset .x2 .x3 .UXTX 0),
   .addSubShift .W64 .SUBS .xzr .x7 .x8 .LSL 0,
   .bCond .NE (12),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .b (-28),
   .addSubImm .W64 .ADD .x0 .x0 64 false,
   .addSubImm .W64 .ADD .x1 .x1 456 false,
   .addSubImm .W64 .SUB .x6 .x6 1 false,
   .b (-76),
   .str .W64 .x0 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .x0 0),
   .logicalImm .W64 .AND .x4 .x4 2,
   .cbz .W64 false .x4 (20),
   .ldr .W64 .X64 false .x2 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x2 .x2 32 false,
   .addSubImm .W64 .ADD .x3 .x2 8 false,
   .bl (-67392),
   .ldr .W64 .X64 false .x0 (.Offset .sp 32),
   .ldr .W64 .X64 false .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .x1 32),
   .ldr .W64 .X64 false .x2 (.Offset .sp 72),
   .addSubShift .W64 .ADD .x1 .x1 .x2 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x0 16),
   .addSubShift .W64 .SUBS .xzr .x2 .x1 .LSL 0,
   .bCond .CS (8),
   .str .W64 .x1 (.Offset .x0 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 128),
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

end Libp2p.CtlPrune.ARM64
