import Arm64.Trusted.ISA.Semantics
import Reference.OnUnsubscribe
import Models.HeapFreeARM64Contract

namespace Libp2p.OnUnsubscribe.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b87bfd,0x910003fd,0xf9000be1,0xf9003be2,0xf9400804,0x91006005,0xf942a426,0xf942a027,0x8b070021,0xd2800000,0xb4000b06,0xf9400027,0xb40001c7,0xf9400827,0xeb0400ff,0x54000161,0x91008022,0xd2800003,0xeb04007f,0x54000160,0x386368a7,0x38636848,0xeb0800ff,0x54000061,0x91000463,0x17fffff9,0x91000400,0x91072021,0xd10004c6,0x17ffffed,0xf9400427,0x924000e8,0xb4000848,0x927ff8e7,0x927cf4e7,0xf9000427,0xf9000fe1,0xf9002fe0,0xf9400be4,0xcb040025,0xf90027e5,0xf9429885,0xf9001fe5,0xf9429c85,0xf90023e5,0xf942a486,0xd37ae4c6,0xf90017e6,0xf942a886,0x8b060086,0xd37ae400,0x8b0000c0,0xf9403be2,0xf9400046,0xf90033e6,0xf941a486,0xf90037e6,0xd2800003,0xb4000305,0xf9400006,0x927f00c6,0xb4000206,0xf90013e0,0xf9001be5,0xf9002be3,0xf9400be0,0x910143e1,0x97ffe249,0xf94013e0,0xf9400fe1,0x910183e2,0xf9400be3,0x910e6063,0x97ffe52b,0xf94013e0,0xf9401be5,0xf9402be3,0xf94017e6,0x8b060000,0xd10004a5,0x91000463,0x17ffffe9,0xf9002bff,0xf9002fff,0xf90033ff,0xf9400be0,0x9100e3e1,0x97ffde15,0xf9400fe0,0xf9400401,0xf9409c02,0xaa020021,0xf9409002,0xaa020021,0xf9409402,0xaa020021,0xb5000041,0xf900001f,0xd2800000,0xa8c87bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .W64 .x1 (.Offset .sp 16),
   .str .W64 .x2 (.Offset .sp 112),
   .ldr .W64 .X64 false .x4 (.Offset .x0 16),
   .addSubImm .W64 .ADD .x5 .x0 24 false,
   .ldr .W64 .X64 false .x6 (.Offset .x1 1352),
   .ldr .W64 .X64 false .x7 (.Offset .x1 1344),
   .addSubShift .W64 .ADD .x1 .x1 .x7 .LSL 0,
   .moveWide .W64 .MOVZ .x0 0 0,
   .cbz .W64 false .x6 (352),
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
   .addSubImm .W64 .ADD .x0 .x0 1 false,
   .addSubImm .W64 .ADD .x1 .x1 456 false,
   .addSubImm .W64 .SUB .x6 .x6 1 false,
   .b (-76),
   .ldr .W64 .X64 false .x7 (.Offset .x1 8),
   .logicalImm .W64 .AND .x8 .x7 1,
   .cbz .W64 false .x8 (264),
   .logicalImm .W64 .AND .x7 .x7 18446744073709551614,
   .logicalImm .W64 .AND .x7 .x7 18446744073709551603,
   .str .W64 .x7 (.Offset .x1 8),
   .str .W64 .x1 (.Offset .sp 24),
   .str .W64 .x0 (.Offset .sp 88),
   .ldr .W64 .X64 false .x4 (.Offset .sp 16),
   .addSubShift .W64 .SUB .x5 .x1 .x4 .LSL 0,
   .str .W64 .x5 (.Offset .sp 72),
   .ldr .W64 .X64 false .x5 (.Offset .x4 1328),
   .str .W64 .x5 (.Offset .sp 56),
   .ldr .W64 .X64 false .x5 (.Offset .x4 1336),
   .str .W64 .x5 (.Offset .sp 64),
   .ldr .W64 .X64 false .x6 (.Offset .x4 1352),
   .bitfield .W64 .UBFM .x6 .x6 58 57,
   .str .W64 .x6 (.Offset .sp 40),
   .ldr .W64 .X64 false .x6 (.Offset .x4 1360),
   .addSubShift .W64 .ADD .x6 .x4 .x6 .LSL 0,
   .bitfield .W64 .UBFM .x0 .x0 58 57,
   .addSubShift .W64 .ADD .x0 .x6 .x0 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .sp 112),
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .str .W64 .x6 (.Offset .sp 96),
   .ldr .W64 .X64 false .x6 (.Offset .x4 840),
   .str .W64 .x6 (.Offset .sp 104),
   .moveWide .W64 .MOVZ .x3 0 0,
   .cbz .W64 false .x5 (96),
   .ldr .W64 .X64 false .x6 (.Offset .x0 0),
   .logicalImm .W64 .AND .x6 .x6 2,
   .cbz .W64 false .x6 (64),
   .str .W64 .x0 (.Offset .sp 32),
   .str .W64 .x5 (.Offset .sp 48),
   .str .W64 .x3 (.Offset .sp 80),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 80 false,
   .bl (-30428),
   .ldr .W64 .X64 false .x0 (.Offset .sp 32),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x2 .sp 96 false,
   .ldr .W64 .X64 false .x3 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x3 .x3 920 false,
   .bl (-27476),
   .ldr .W64 .X64 false .x0 (.Offset .sp 32),
   .ldr .W64 .X64 false .x5 (.Offset .sp 48),
   .ldr .W64 .X64 false .x3 (.Offset .sp 80),
   .ldr .W64 .X64 false .x6 (.Offset .sp 40),
   .addSubShift .W64 .ADD .x0 .x0 .x6 .LSL 0,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .b (-92),
   .str .W64 .xzr (.Offset .sp 80),
   .str .W64 .xzr (.Offset .sp 88),
   .str .W64 .xzr (.Offset .sp 96),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 56 false,
   .bl (-34732),
   .ldr .W64 .X64 false .x0 (.Offset .sp 24),
   .ldr .W64 .X64 false .x1 (.Offset .x0 8),
   .ldr .W64 .X64 false .x2 (.Offset .x0 312),
   .logicalShift .W64 .ORR .x1 .x1 .x2 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x0 288),
   .logicalShift .W64 .ORR .x1 .x1 .x2 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x0 296),
   .logicalShift .W64 .ORR .x1 .x1 .x2 .LSL 0,
   .cbz .W64 true .x1 (8),
   .str .W64 .xzr (.Offset .x0 0),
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

end Libp2p.OnUnsubscribe.ARM64
