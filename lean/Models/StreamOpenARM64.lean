import Arm64.Trusted.ISA.Semantics
import Reference.StreamOpen

namespace Libp2p.StreamOpen.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b37bfd, 0x910003fd, 0xf9000be0, 0xf9000fe1, 0xf90013e2, 0xf9400023, 0xf9001be3, 0x8b000063, 0xf9400464, 0xd2800005, 0xf276009f, 0x54000101, 0xf942e865, 0xd2800026, 0xf27f009f, 0x54000040, 0xd2800046, 0x8b0500c6, 0xf902e866, 0xf9001fe5, 0xd2800024, 0xf90023e4, 0x9100c3e1, 0x910123e2, 0x97ffb958, 0xf94027e3, 0xb4000963, 0xf9400be0, 0xf9400fe4, 0xf9001be3, 0x8b000063, 0xd2800065, 0xf9000c65, 0xf9400485, 0xf900b065, 0xf9400885, 0xf9001865, 0xf9400c85, 0xf9009065, 0xf9401085, 0xf9009465, 0xd2800265, 0xf9001fe5, 0x9100c3e1, 0x10f61dc2, 0x97ffbadf, 0xb50000e0, 0xf9400be0, 0x9100c3e1, 0x97ffba6b, 0xb5000060, 0xf9401be3, 0x14000036, 0xf9400be0, 0xf9401be3, 0x8b000063, 0xf9400fe4, 0xf9400084, 0xf9002be4, 0xd2800005, 0xf9001fe5, 0xf90037e5, 0xf9409065, 0xf90023e5, 0x9117c085, 0xf9002fe5, 0x8b000084, 0xf942f885, 0xf90027e5, 0xf942fc85, 0xf90053e5, 0xf9430485, 0xf90057e5, 0xf942dc85, 0xf9005be5, 0xf9400c65, 0xf9003be5, 0xf9403065, 0xf9003fe5, 0xf9403465, 0xf90043e5, 0xf9400065, 0xd3607ca5, 0xd360fca5, 0xf90047e5, 0xf9403865, 0xf9004be5, 0x92800006, 0xf9004fe6, 0xd2800007, 0xeb0600bf, 0x540000c0, 0xf9429007, 0xd2802e06, 0x9b067ca5, 0x8b0500e7, 0x9101e0e7, 0xf90033e7, 0x9100c3e1, 0x97fffeb9, 0x14000005, 0xf9400be0, 0xf9400fe1, 0x91006021, 0x97ff9974, 0xd2800003, 0xf94013e2, 0xf9000043, 0xd2800000, 0xa8cd7bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-208)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .str .X64 .x3 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x3 .x3 .x0 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x3 8),
   .moveWide .W64 .MOVZ .x5 0 0,
   .logicalImm .W64 .ANDS .xzr .x4 1024,
   .bCond .NE 32,
   .ldr .W64 .X64 false .x5 (.Offset .x3 1488),
   .moveWide .W64 .MOVZ .x6 1 0,
   .logicalImm .W64 .ANDS .xzr .x4 2,
   .bCond .EQ 8,
   .moveWide .W64 .MOVZ .x6 2 0,
   .addSubShift .W64 .ADD .x6 .x6 .x5 .LSL 0,
   .str .X64 .x6 (.Offset .x3 1488),
   .str .X64 .x5 (.Offset .sp 56),
   .moveWide .W64 .MOVZ .x4 1 0,
   .str .X64 .x4 (.Offset .sp 64),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .addSubImm .W64 .ADD .x2 .sp 72 false,
   .bl (-72352),
   .ldr .W64 .X64 false .x3 (.Offset .sp 72),
   .cbz .W64 false .x3 300,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .sp 24),
   .str .X64 .x3 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x3 .x3 .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x5 3 0,
   .str .X64 .x5 (.Offset .x3 24),
   .ldr .W64 .X64 false .x5 (.Offset .x4 8),
   .str .X64 .x5 (.Offset .x3 352),
   .ldr .W64 .X64 false .x5 (.Offset .x4 16),
   .str .X64 .x5 (.Offset .x3 48),
   .ldr .W64 .X64 false .x5 (.Offset .x4 24),
   .str .X64 .x5 (.Offset .x3 288),
   .ldr .W64 .X64 false .x5 (.Offset .x4 32),
   .str .X64 .x5 (.Offset .x3 296),
   .moveWide .W64 .MOVZ .x5 19 0,
   .str .X64 .x5 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .adr false .x2 (-80968),
   .bl (-70788),
   .cbz .W64 true .x0 28,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-71252),
   .cbz .W64 true .x0 12,
   .ldr .W64 .X64 false .x3 (.Offset .sp 48),
   .b 216,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x3 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x3 .x3 .x0 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .x4 0),
   .str .X64 .x4 (.Offset .sp 80),
   .moveWide .W64 .MOVZ .x5 0 0,
   .str .X64 .x5 (.Offset .sp 56),
   .str .X64 .x5 (.Offset .sp 104),
   .ldr .W64 .X64 false .x5 (.Offset .x3 288),
   .str .X64 .x5 (.Offset .sp 64),
   .addSubImm .W64 .ADD .x5 .x4 1520 false,
   .str .X64 .x5 (.Offset .sp 88),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 1520),
   .str .X64 .x5 (.Offset .sp 72),
   .ldr .W64 .X64 false .x5 (.Offset .x4 1528),
   .str .X64 .x5 (.Offset .sp 160),
   .ldr .W64 .X64 false .x5 (.Offset .x4 1544),
   .str .X64 .x5 (.Offset .sp 168),
   .ldr .W64 .X64 false .x5 (.Offset .x4 1464),
   .str .X64 .x5 (.Offset .sp 176),
   .ldr .W64 .X64 false .x5 (.Offset .x3 24),
   .str .X64 .x5 (.Offset .sp 112),
   .ldr .W64 .X64 false .x5 (.Offset .x3 96),
   .str .X64 .x5 (.Offset .sp 120),
   .ldr .W64 .X64 false .x5 (.Offset .x3 104),
   .str .X64 .x5 (.Offset .sp 128),
   .ldr .W64 .X64 false .x5 (.Offset .x3 0),
   .bitfield .W64 .UBFM .x5 .x5 32 31,
   .bitfield .W64 .UBFM .x5 .x5 32 63,
   .str .X64 .x5 (.Offset .sp 136),
   .ldr .W64 .X64 false .x5 (.Offset .x3 112),
   .str .X64 .x5 (.Offset .sp 144),
   .moveWide .W64 .MOVN .x6 0 0,
   .str .X64 .x6 (.Offset .sp 152),
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .EQ 24,
   .ldr .W64 .X64 false .x7 (.Offset .x0 1312),
   .moveWide .W64 .MOVZ .x6 368 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr,
   .addSubShift .W64 .ADD .x7 .x7 .x5 .LSL 0,
   .addSubImm .W64 .ADD .x7 .x7 120 false,
   .str .X64 .x7 (.Offset .sp 96),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-1308),
   .b 20,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x1 .x1 24 false,
   .bl (-105008),
   .moveWide .W64 .MOVZ .x3 0 0,
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .str .X64 .x3 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 208),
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

end Libp2p.StreamOpen.ARM64
