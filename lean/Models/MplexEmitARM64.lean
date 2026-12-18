import Requirements.MplexHeaderARM64Equal
import Requirements.ChunkTakeARM64Equal
import Arm64.Trusted.ISA.Semantics

namespace Libp2p.MplexEmit.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b37bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb, 0xaa0003fb, 0xaa0303fc, 0xf9400434, 0xa9415833, 0x8b140374, 0x8b130053, 0xaa1303f5, 0x8b160276, 0xf9400e97, 0xf9400a98, 0xf27b02ff, 0x54000100, 0xcb1502c9, 0xf100413f, 0x54000dc3, 0x924002f9, 0x91001739, 0xd280001a, 0x14000034, 0xf27f02ff, 0x54000220, 0xcb1502c9, 0xf100c13f, 0x54000ca3, 0xd2800019, 0xd280001a, 0xaa1803e9, 0xd280014c, 0x910183ee, 0x9acc092b, 0x9b0ca56d, 0x9100c1ad, 0x383a69cd, 0x9100075a, 0xaa0b03e9, 0xb5ffff49, 0x14000022, 0xf9402e89, 0xb100053f, 0x540001c0, 0xcb1502cb, 0xf100457f, 0x54000a43, 0xd100416b, 0x8b090369, 0xf940052a, 0xf940092c, 0xcb0c015a, 0xeb0b035f, 0x9a8b335a, 0x924002f9, 0x91000739, 0x14000012, 0xf27d02ff, 0x54000140, 0xf27c02ff, 0x54000101, 0xcb1502c9, 0xf100413f, 0x54000823, 0x924002f9, 0x91000f39, 0xd280001a, 0x14000007, 0x927a02e9, 0xb4000769, 0xf27c02ff, 0x54000720, 0xb27802f7, 0x14000037, 0xd37df301, 0xaa190021, 0xaa1a03e2, 0xaa1503e0, 0xa9080be1, 0xf90063e0, 0x910203e0, 0x910243e1, 0x97fffea3, 0xf94063e0, 0xf9404be1, 0x910263e3, 0x38401462, 0x38001402, 0xf1000421, 0x54ffffa1, 0xf94057e1, 0x9102c3e3, 0x38401462, 0x38001402, 0xf1000421, 0x54ffffa1, 0xaa0003f5, 0xb40000f9, 0xf1000f3f, 0x54000183, 0xf100173f, 0x54000323, 0xb27802f7, 0x14000019, 0x910183ee, 0xd100075a, 0x387a69c9, 0x380016a9, 0xb5ffffba, 0x927efaf7, 0x17ffffbb, 0xaa1403e0, 0xaa1503e1, 0xaa1a03e2, 0xf9402c03, 0xcb1b0000, 0x92400824, 0xa9080be3, 0xa90913e0, 0x927df022, 0xaa1b03e0, 0x910203e1, 0x97fffe87, 0xf94047e0, 0x8b0002b5, 0x17ffffac, 0xb27c02f7, 0x17ffffc5, 0xf9000e97, 0xcb1302a9, 0xf9000389, 0xd2800000, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8cd7bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-208)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16),
   .stp .W64 .x21 .x22 (.Offset .sp 32),
   .stp .W64 .x23 .x24 (.Offset .sp 48),
   .stp .W64 .x25 .x26 (.Offset .sp 64),
   .stp .W64 .x27 .x28 (.Offset .sp 80),
   .logicalShift .W64 .ORR .x27 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x28 .xzr .x3 .LSL 0,
   .ldr .W64 .X64 false .x20 (.Offset .x1 8),
   .ldp .W64 false .x19 .x22 (.Offset .x1 16),
   .addSubShift .W64 .ADD .x20 .x27 .x20 .LSL 0,
   .addSubShift .W64 .ADD .x19 .x2 .x19 .LSL 0,
   .logicalShift .W64 .ORR .x21 .xzr .x19 .LSL 0,
   .addSubShift .W64 .ADD .x22 .x19 .x22 .LSL 0,
   .ldr .W64 .X64 false .x23 (.Offset .x20 24),
   .ldr .W64 .X64 false .x24 (.Offset .x20 16),
   .logicalImm .W64 .ANDS .xzr .x23 32,
   .bCond .EQ (32),
   .addSubShift .W64 .SUB .x9 .x22 .x21 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x9 16 false,
   .bCond .CC (440),
   .logicalImm .W64 .AND .x25 .x23 1,
   .addSubImm .W64 .ADD .x25 .x25 5 false,
   .moveWide .W64 .MOVZ .x26 0 0,
   .b (208),
   .logicalImm .W64 .ANDS .xzr .x23 2,
   .bCond .EQ (68),
   .addSubShift .W64 .SUB .x9 .x22 .x21 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x9 48 false,
   .bCond .CC (404),
   .moveWide .W64 .MOVZ .x25 0 0,
   .moveWide .W64 .MOVZ .x26 0 0,
   .logicalShift .W64 .ORR .x9 .xzr .x24 .LSL 0,
   .moveWide .W64 .MOVZ .x12 10 0,
   .addSubImm .W64 .ADD .x14 .sp 96 false,
   .dataProc2 .W64 .UDIV .x11 .x9 .x12,
   .dataProc3 .W64 .MSUB .x13 .x11 .x12 .x9,
   .addSubImm .W64 .ADD .x13 .x13 48 false,
   .str .B8 .x13 (.RegOffset .x14 .x26 .UXTX 0),
   .addSubImm .W64 .ADD .x26 .x26 1 false,
   .logicalShift .W64 .ORR .x9 .xzr .x11 .LSL 0,
   .cbz .W64 true .x9 (-24),
   .b (136),
   .ldr .W64 .X64 false .x9 (.Offset .x20 88),
   .addSubImm .W64 .ADDS .xzr .x9 1 false,
   .bCond .EQ (56),
   .addSubShift .W64 .SUB .x11 .x22 .x21 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x11 17 false,
   .bCond .CC (328),
   .addSubImm .W64 .SUB .x11 .x11 16 false,
   .addSubShift .W64 .ADD .x9 .x27 .x9 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x9 8),
   .ldr .W64 .X64 false .x12 (.Offset .x9 16),
   .addSubShift .W64 .SUB .x26 .x10 .x12 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x26 .x11 .LSL 0,
   .condSelect .W64 .CSEL .x26 .x26 .x11 .CC,
   .logicalImm .W64 .AND .x25 .x23 1,
   .addSubImm .W64 .ADD .x25 .x25 1 false,
   .b (72),
   .logicalImm .W64 .ANDS .xzr .x23 8,
   .bCond .EQ (40),
   .logicalImm .W64 .ANDS .xzr .x23 16,
   .bCond .NE (32),
   .addSubShift .W64 .SUB .x9 .x22 .x21 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x9 16 false,
   .bCond .CC (260),
   .logicalImm .W64 .AND .x25 .x23 1,
   .addSubImm .W64 .ADD .x25 .x25 3 false,
   .moveWide .W64 .MOVZ .x26 0 0,
   .b (28),
   .logicalImm .W64 .AND .x9 .x23 64,
   .cbz .W64 false .x9 (236),
   .logicalImm .W64 .ANDS .xzr .x23 16,
   .bCond .EQ (228),
   .logicalImm .W64 .ORR .x23 .x23 256,
   .b (220),
   .bitfield .W64 .UBFM .x1 .x24 61 60,
   .logicalShift .W64 .ORR .x1 .x1 .x25 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x26 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0,
   .stp .W64 .x1 .x2 (.Offset .sp 128),
   .str .X64 .x0 (.Offset .sp 192),
   .addSubImm .W64 .ADD .x0 .sp 128 false,
   .addSubImm .W64 .ADD .x1 .sp 144 false,
   .bl (-1396),
   .ldr .W64 .X64 false .x0 (.Offset .sp 192),
   .ldr .W64 .X64 false .x1 (.Offset .sp 144),
   .addSubImm .W64 .ADD .x3 .sp 152 false,
   .ldr .W32 .B8 false .x2 (.PostIndex .x3 1),
   .str .B8 .x2 (.PostIndex .x0 1),
   .addSubImm .W64 .SUBS .x1 .x1 1 false,
   .bCond .NE (-12),
   .ldr .W64 .X64 false .x1 (.Offset .sp 168),
   .addSubImm .W64 .ADD .x3 .sp 176 false,
   .ldr .W32 .B8 false .x2 (.PostIndex .x3 1),
   .str .B8 .x2 (.PostIndex .x0 1),
   .addSubImm .W64 .SUBS .x1 .x1 1 false,
   .bCond .NE (-12),
   .logicalShift .W64 .ORR .x21 .xzr .x0 .LSL 0,
   .cbz .W64 false .x25 (28),
   .addSubImm .W64 .SUBS .xzr .x25 3 false,
   .bCond .CC (48),
   .addSubImm .W64 .SUBS .xzr .x25 5 false,
   .bCond .CC (100),
   .logicalImm .W64 .ORR .x23 .x23 256,
   .b (100),
   .addSubImm .W64 .ADD .x14 .sp 96 false,
   .addSubImm .W64 .SUB .x26 .x26 1 false,
   .ldr .W32 .B8 false .x9 (.RegOffset .x14 .x26 .UXTX 0),
   .str .B8 .x9 (.PostIndex .x21 1),
   .cbz .W64 true .x26 (-12),
   .logicalImm .W64 .AND .x23 .x23 18446744073709551613,
   .b (-276),
   .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x21 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr .x26 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x0 88),
   .addSubShift .W64 .SUB .x0 .x0 .x27 .LSL 0,
   .logicalImm .W64 .AND .x4 .x1 7,
   .stp .W64 .x3 .x2 (.Offset .sp 128),
   .stp .W64 .x0 .x4 (.Offset .sp 144),
   .logicalImm .W64 .AND .x2 .x1 18446744073709551608,
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 128 false,
   .bl (-1508),
   .ldr .W64 .X64 false .x0 (.Offset .sp 136),
   .addSubShift .W64 .ADD .x21 .x21 .x0 .LSL 0,
   .b (-336),
   .logicalImm .W64 .ORR .x23 .x23 16,
   .b (-236),
   .str .X64 .x23 (.Offset .x20 24),
   .addSubShift .W64 .SUB .x9 .x21 .x19 .LSL 0,
   .str .X64 .x9 (.Offset .x28 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 208),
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


/-- Physical VarintPut displacement in the linked core. -/
abbrev placement : MplexHeader.ARM64.Placement :=
  ⟨-39776, by decide +kernel, by decide +kernel⟩

end Libp2p.MplexEmit.ARM64
