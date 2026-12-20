import Arm64.Trusted.ISA.Semantics
import Reference.PeerScore
import Models.HeapFreeARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
namespace Libp2p.PeerScore.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b67bfd,0x910003fd,0xa90153f3,0xa9025bf5,0xa90363f7,0xa9046bf9,0xa90573fb,0xaa0003fb,0xaa0103f3,0xf9400057,0xaa0303fa,0xaa0103e0,0x9e6703f0,0xf941cf69,0xb4000e89,0xcb1b0000,0xf9003be0,0xaa1b03e0,0x9101c3e1,0x9101e3e2,0x97ffe4fc,0xf9403fe0,0xaa0003f4,0xd2800015,0xf942a776,0xeb1602bf,0x540008e2,0xaa1503e0,0xf90043e0,0xaa1b03e0,0x910203e1,0x910223e2,0x97ffffcc,0xf94047e0,0xb40007a0,0x8b000360,0xaa0003f8,0xaa1403e0,0xaa1503e1,0xf90043e0,0xf90047e1,0xf9004fe4,0xaa1b03e0,0x910203e1,0x910243e2,0x97ffe503,0xf9404be0,0xf94047e1,0xf9404fe4,0x8b000360,0xaa0003f9,0x9e6703f1,0xf9400329,0xf27f013f,0x54000320,0xf940072a,0xcb0a02ea,0xf9400b0b,0xf100017f,0x9a9f156b,0x9acb094c,0x9e630180,0xfd400f01,0x1e615800,0xfd400701,0x1e610807,0x1e672a31,0xf9402f0b,0xeb0b015f,0x54000149,0xfd401320,0xfd402701,0x1e612000,0x540000c5,0x1e603820,0x1e600800,0xfd401f01,0x1e610807,0x1e672a31,0xfd400f20,0xfd401301,0x1e610807,0x1e672a31,0xfd401720,0xfd403701,0x1e610807,0x1e672a31,0xfd401b20,0x1e600800,0xfd403f01,0x1e610807,0x1e672a31,0xfd400301,0x1e610a27,0x1e672a10,0x910006b5,0x17ffffb9,0xfd420b61,0x1e602028,0x5400004d,0x1e615a10,0xfd403e60,0xfd41f361,0x1e610807,0x1e672a10,0xfd0033f0,0xaa1b03e0,0x91018261,0x9101a3e2,0x9400001f,0xf94037e0,0xfd4033f0,0xf941fb69,0xeb09001f,0x540000e9,0xcb090000,0x9e630000,0x1e600800,0xfd41f761,0x1e610807,0x1e672a10,0xfd404260,0xfd420361,0x1e612000,0x540000cd,0x1e613800,0x1e600800,0xfd41ff61,0x1e610807,0x1e672a10,0xfd000350,0xd2800000,0xa94573fb,0xa9446bf9,0xa94363f7,0xa9425bf5,0xa94153f3,0xa8ca7bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-160)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16),
   .stp .W64 .x21 .x22 (.Offset .sp 32),
   .stp .W64 .x23 .x24 (.Offset .sp 48),
   .stp .W64 .x25 .x26 (.Offset .sp 64),
   .stp .W64 .x27 .x28 (.Offset .sp 80),
   .logicalShift .W64 .ORR .x27 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false .x23 (.Offset .x2 0),
   .logicalShift .W64 .ORR .x26 .xzr .x3 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0,
   .fmovGprVec true 1 0 7 31 16,
   .ldr .W64 .X64 false .x9 (.Offset .x27 920),
   .cbz .W64 false .x9 (464),
   .addSubShift .W64 .SUB .x0 .x0 .x27 .LSL 0,
   .str .W64 .x0 (.Offset .sp 112),
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 112 false,
   .addSubImm .W64 .ADD .x2 .sp 120 false,
   .bl (-27664),
   .ldr .W64 .X64 false .x0 (.Offset .sp 120),
   .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x21 0 0,
   .ldr .W64 .X64 false .x22 (.Offset .x27 1352),
   .addSubShift .W64 .SUBS .xzr .x21 .x22 .LSL 0,
   .bCond .CS (284),
   .logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0,
   .str .W64 .x0 (.Offset .sp 128),
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 128 false,
   .addSubImm .W64 .ADD .x2 .sp 136 false,
   .bl (-208),
   .ldr .W64 .X64 false .x0 (.Offset .sp 136),
   .cbz .W64 false .x0 (244),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .logicalShift .W64 .ORR .x24 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x21 .LSL 0,
   .str .W64 .x0 (.Offset .sp 128),
   .str .W64 .x1 (.Offset .sp 136),
   .str .W64 .x4 (.Offset .sp 152),
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 128 false,
   .addSubImm .W64 .ADD .x2 .sp 144 false,
   .bl (-27636),
   .ldr .W64 .X64 false .x0 (.Offset .sp 144),
   .ldr .W64 .X64 false .x1 (.Offset .sp 136),
   .ldr .W64 .X64 false .x4 (.Offset .sp 152),
   .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0,
   .logicalShift .W64 .ORR .x25 .xzr .x0 .LSL 0,
   .fmovGprVec true 1 0 7 31 17,
   .ldr .W64 .X64 false .x9 (.Offset .x25 0),
   .logicalImm .W64 .ANDS .xzr .x9 2,
   .bCond .EQ (100),
   .ldr .W64 .X64 false .x10 (.Offset .x25 8),
   .addSubShift .W64 .SUB .x10 .x23 .x10 .LSL 0,
   .ldr .W64 .X64 false .x11 (.Offset .x24 16),
   .addSubImm .W64 .SUBS .xzr .x11 0 false,
   .condSelect .W64 .CSINC .x11 .x11 .xzr .NE,
   .dataProc2 .W64 .UDIV .x12 .x10 .x11,
   .fmovGprVec true 1 0 3 12 0,
   .ldrSimd .D64 1 (.Offset .x24 24),
   .fpDataProc2 1 1 5 0 0,
   .ldrSimd .D64 1 (.Offset .x24 8),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 17 17,
   .ldr .W64 .X64 false .x11 (.Offset .x24 88),
   .addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0,
   .bCond .LS (40),
   .ldrSimd .D64 0 (.Offset .x25 32),
   .ldrSimd .D64 1 (.Offset .x24 72),
   .fpCompare 1 1 0 0 0,
   .bCond .PL (24),
   .fpDataProc2 1 0 3 1 0,
   .fpDataProc2 1 0 0 0 0,
   .ldrSimd .D64 1 (.Offset .x24 56),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 17 17,
   .ldrSimd .D64 0 (.Offset .x25 24),
   .ldrSimd .D64 1 (.Offset .x24 32),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 17 17,
   .ldrSimd .D64 0 (.Offset .x25 40),
   .ldrSimd .D64 1 (.Offset .x24 104),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 17 17,
   .ldrSimd .D64 0 (.Offset .x25 48),
   .fpDataProc2 1 0 0 0 0,
   .ldrSimd .D64 1 (.Offset .x24 120),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 17 17,
   .ldrSimd .D64 1 (.Offset .x24 0),
   .fpDataProc2 1 1 0 17 7,
   .fpDataProc2 1 7 2 16 16,
   .addSubImm .W64 .ADD .x21 .x21 1 false,
   .b (-284),
   .ldrSimd .D64 1 (.Offset .x27 1040),
   .fpCompare 1 0 0 1 8,
   .bCond .LE (8),
   .fpDataProc2 1 1 5 16 16,
   .ldrSimd .D64 0 (.Offset .x19 120),
   .ldrSimd .D64 1 (.Offset .x27 992),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 16 16,
   .strSimd .D64 16 (.Offset .sp 96),
   .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x19 96 false,
   .addSubImm .W64 .ADD .x2 .sp 104 false,
   .bl (124),
   .ldr .W64 .X64 false .x0 (.Offset .sp 104),
   .ldrSimd .D64 16 (.Offset .sp 96),
   .ldr .W64 .X64 false .x9 (.Offset .x27 1008),
   .addSubShift .W64 .SUBS .xzr .x0 .x9 .LSL 0,
   .bCond .LS (28),
   .addSubShift .W64 .SUB .x0 .x0 .x9 .LSL 0,
   .fmovGprVec true 1 0 3 0 0,
   .fpDataProc2 1 0 0 0 0,
   .ldrSimd .D64 1 (.Offset .x27 1000),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 16 16,
   .ldrSimd .D64 0 (.Offset .x19 128),
   .ldrSimd .D64 1 (.Offset .x27 1024),
   .fpCompare 1 1 0 0 0,
   .bCond .LE (24),
   .fpDataProc2 1 1 3 0 0,
   .fpDataProc2 1 0 0 0 0,
   .ldrSimd .D64 1 (.Offset .x27 1016),
   .fpDataProc2 1 1 0 0 7,
   .fpDataProc2 1 7 2 16 16,
   .strSimd .D64 16 (.Offset .x26 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 160),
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

end Libp2p.PeerScore.ARM64
