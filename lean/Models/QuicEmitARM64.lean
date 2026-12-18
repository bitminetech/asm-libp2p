import Requirements.QResetARM64Equal
import Requirements.QEventARM64Equal
import Requirements.StreamHandleARM64Equal
import Requirements.QRoom
import Requirements.ChunkTakeARM64Equal
import Arm64.Trusted.ISA.Semantics

namespace Libp2p.QuicEmit.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b87bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb, 0xaa0003fb, 0xaa0203f6, 0xa9405033, 0x8b140374, 0xf9400e97, 0xf9400a98, 0xf27b02ff, 0x54000140, 0xb40000f8, 0xf90033f8, 0xf942f360, 0x8b000360, 0x910183e1, 0x97ffe3c8, 0xb5000fc0, 0xb27802f7, 0x1400007a, 0xf27f02ff, 0x54000380, 0xd2800060, 0xd2800401, 0xa90607e0, 0xf942f360, 0x8b000360, 0x910183e1, 0x9101c3e2, 0x97ffe38f, 0xb50000c0, 0xf942f360, 0x8b000360, 0xf9403be9, 0x8b090000, 0x14000002, 0xd2800000, 0xb4000d40, 0xaa0003f5, 0xf9000ab3, 0xcb1b0283, 0xf90033e3, 0xaa1b03e0, 0x910183e1, 0x9101a3e2, 0x97ffb7d3, 0xf94037e3, 0xf9000ea3, 0x927efaf7, 0xb4000b98, 0xf9402e89, 0xb100053f, 0x540007c0, 0xf942876a, 0xf940b68b, 0xeb0b0159, 0x54000aa9, 0xd1004129, 0x8b090369, 0xf9400d2a, 0xf940112b, 0xcb0b014a, 0xeb0a033f, 0x9a8a3339, 0xd288000a, 0xeb0a033f, 0x9a8a3339, 0xf942f360, 0x8b000360, 0x910183e1, 0x97ffe35a, 0xf94033e0, 0xf100a01f, 0x540008c9, 0xd100a000, 0xeb00033f, 0x9a803339, 0x91009f21, 0x927df021, 0xd2800080, 0xa90607e0, 0xf942f360, 0x8b000360, 0x910183e1, 0x9101c3e2, 0x97ffe357, 0xb50000c0, 0xf942f360, 0x8b000360, 0xf9403be9, 0x8b090000, 0x14000002, 0xd2800000, 0xb4000640, 0xaa0003f5, 0xf9000ab8, 0xf9000eb9, 0xaa1403e0, 0x910082a1, 0xaa1903e2, 0xf9402c03, 0xcb1b0000, 0x92400824, 0xa9060be3, 0xa90713e0, 0x927df022, 0xaa1b03e0, 0x910183e1, 0x97ffc0a4, 0xf94037e0, 0xf940b689, 0x8b190129, 0xf900b689, 0x17ffffc1, 0xf27d02ff, 0x540002a0, 0xf27c02ff, 0x54000261, 0xd28000a0, 0xd2800301, 0xa90607e0, 0xf942f360, 0x8b000360, 0x910183e1, 0x9101c3e2, 0x97ffe32f, 0xb50000c0, 0xf942f360, 0x8b000360, 0xf9403be9, 0x8b090000, 0x14000002, 0xd2800000, 0xb4000140, 0xf9000818, 0xb27c02f7, 0xd2800a0a, 0x8a0a02e9, 0xeb0a013f, 0x54000041, 0xb27802f7, 0xd2800009, 0x14000002, 0xd2800029, 0xf9000e97, 0xf90002c9, 0xd2800000, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c87bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16),
   .stp .W64 .x21 .x22 (.Offset .sp 32),
   .stp .W64 .x23 .x24 (.Offset .sp 48),
   .stp .W64 .x25 .x26 (.Offset .sp 64),
   .stp .W64 .x27 .x28 (.Offset .sp 80),
   .logicalShift .W64 .ORR .x27 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x22 .xzr .x2 .LSL 0,
   .ldp .W64 false .x19 .x20 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x20 .x27 .x20 .LSL 0,
   .ldr .W64 .X64 false .x23 (.Offset .x20 24),
   .ldr .W64 .X64 false .x24 (.Offset .x20 16),
   .logicalImm .W64 .ANDS .xzr .x23 32,
   .bCond .EQ 40,
   .cbz .W64 false .x24 28,
   .str .X64 .x24 (.Offset .sp 96),
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .bl (-28896),
   .cbz .W64 true .x0 504,
   .logicalImm .W64 .ORR .x23 .x23 256,
   .b (488),
   .logicalImm .W64 .ANDS .xzr .x23 2,
   .bCond .EQ 112,
   .moveWide .W64 .MOVZ .x0 3 0,
   .moveWide .W64 .MOVZ .x1 32 0,
   .stp .W64 .x0 .x1 (.Offset .sp 96),
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .addSubImm .W64 .ADD .x2 .sp 112 false,
   .bl (-29124),
   .cbz .W64 true .x0 24,
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .sp 112),
   .addSubShift .W64 .ADD .x0 .x0 .x9 .LSL 0,
   .b (8),
   .moveWide .W64 .MOVZ .x0 0 0,
   .cbz .W64 false .x0 424,
   .logicalShift .W64 .ORR .x21 .xzr .x0 .LSL 0,
   .str .X64 .x19 (.Offset .x21 16),
   .addSubShift .W64 .SUB .x3 .x20 .x27 .LSL 0,
   .str .X64 .x3 (.Offset .sp 96),
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .addSubImm .W64 .ADD .x2 .sp 104 false,
   .bl (-73908),
   .ldr .W64 .X64 false .x3 (.Offset .sp 104),
   .str .X64 .x3 (.Offset .x21 24),
   .logicalImm .W64 .AND .x23 .x23 18446744073709551613,
   .cbz .W64 false .x24 368,
   .ldr .W64 .X64 false .x9 (.Offset .x20 88),
   .addSubImm .W64 .ADDS .xzr .x9 1 false,
   .bCond .EQ 248,
   .ldr .W64 .X64 false .x10 (.Offset .x27 1288),
   .ldr .W64 .X64 false .x11 (.Offset .x20 360),
   .addSubShift .W64 .SUBS .x25 .x10 .x11 .LSL 0,
   .bCond .LS 340,
   .addSubImm .W64 .SUB .x9 .x9 16 false,
   .addSubShift .W64 .ADD .x9 .x27 .x9 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x9 24),
   .ldr .W64 .X64 false .x11 (.Offset .x9 32),
   .addSubShift .W64 .SUB .x10 .x10 .x11 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x25 .x10 .LSL 0,
   .condSelect .W64 .CSEL .x25 .x25 .x10 .CC,
   .moveWide .W64 .MOVZ .x10 16384 0,
   .addSubShift .W64 .SUBS .xzr .x25 .x10 .LSL 0,
   .condSelect .W64 .CSEL .x25 .x25 .x10 .CC,
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .bl (-29336),
   .ldr .W64 .X64 false .x0 (.Offset .sp 96),
   .addSubImm .W64 .SUBS .xzr .x0 40 false,
   .bCond .LS 280,
   .addSubImm .W64 .SUB .x0 .x0 40 false,
   .addSubShift .W64 .SUBS .xzr .x25 .x0 .LSL 0,
   .condSelect .W64 .CSEL .x25 .x25 .x0 .CC,
   .addSubImm .W64 .ADD .x1 .x25 39 false,
   .logicalImm .W64 .AND .x1 .x1 18446744073709551608,
   .moveWide .W64 .MOVZ .x0 4 0,
   .stp .W64 .x0 .x1 (.Offset .sp 96),
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .addSubImm .W64 .ADD .x2 .sp 112 false,
   .bl (-29348),
   .cbz .W64 true .x0 24,
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .sp 112),
   .addSubShift .W64 .ADD .x0 .x0 .x9 .LSL 0,
   .b (8),
   .moveWide .W64 .MOVZ .x0 0 0,
   .cbz .W64 false .x0 200,
   .logicalShift .W64 .ORR .x21 .xzr .x0 .LSL 0,
   .str .X64 .x24 (.Offset .x21 16),
   .str .X64 .x25 (.Offset .x21 24),
   .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x21 32 false,
   .logicalShift .W64 .ORR .x2 .xzr .x25 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x0 88),
   .addSubShift .W64 .SUB .x0 .x0 .x27 .LSL 0,
   .logicalImm .W64 .AND .x4 .x1 7,
   .stp .W64 .x3 .x2 (.Offset .sp 96),
   .stp .W64 .x0 .x4 (.Offset .sp 112),
   .logicalImm .W64 .AND .x2 .x1 18446744073709551608,
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .bl (-64880),
   .ldr .W64 .X64 false .x0 (.Offset .sp 104),
   .ldr .W64 .X64 false .x9 (.Offset .x20 360),
   .addSubShift .W64 .ADD .x9 .x9 .x25 .LSL 0,
   .str .X64 .x9 (.Offset .x20 360),
   .b (-252),
   .logicalImm .W64 .ANDS .xzr .x23 8,
   .bCond .EQ 84,
   .logicalImm .W64 .ANDS .xzr .x23 16,
   .bCond .NE 76,
   .moveWide .W64 .MOVZ .x0 5 0,
   .moveWide .W64 .MOVZ .x1 24 0,
   .stp .W64 .x0 .x1 (.Offset .sp 96),
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .addSubImm .W64 .ADD .x2 .sp 112 false,
   .bl (-29508),
   .cbz .W64 true .x0 24,
   .ldr .W64 .X64 false .x0 (.Offset .x27 1504),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .sp 112),
   .addSubShift .W64 .ADD .x0 .x0 .x9 .LSL 0,
   .b (8),
   .moveWide .W64 .MOVZ .x0 0 0,
   .cbz .W64 false .x0 40,
   .str .X64 .x24 (.Offset .x0 16),
   .logicalImm .W64 .ORR .x23 .x23 16,
   .moveWide .W64 .MOVZ .x10 80 0,
   .logicalShift .W64 .AND .x9 .x23 .x10 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
   .bCond .NE 8,
   .logicalImm .W64 .ORR .x23 .x23 256,
   .moveWide .W64 .MOVZ .x9 0 0,
   .b (8),
   .moveWide .W64 .MOVZ .x9 1 0,
   .str .X64 .x23 (.Offset .x20 24),
   .str .X64 .x9 (.Offset .x22 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 128),
   .ret .lr]

set_option maxRecDepth 30000 in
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

end Libp2p.QuicEmit.ARM64
