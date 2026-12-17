import Arm64.Trusted.ISA.Semantics
import Reference.OnDial

namespace Libp2p.OnDial.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0xf9400064, 0xf9403825, 0xd2800026, 0x8b0528c5, 0xa90293e5, 0x9100a3e1, 0x9100e3e2, 0x940044e9, 0xa94107e0, 0xf94013e2, 0xf9401fe3, 0xf9400844, 0x91006085, 0xf9400046, 0xcb0500c6, 0x8b050045, 0xf9400827, 0xb5000163, 0xf10080df, 0x540006e3, 0xd2800408, 0xd2800129, 0xa90024a8, 0xd280008a, 0xa90128a7, 0x91008084, 0xf9000844, 0x1400002f, 0x8b030008, 0xf9000d07, 0xa941a829, 0xa9022909, 0xa942a829, 0xa9032909, 0xf9401c29, 0xf9002509, 0x9101002a, 0x9101410b, 0xb40000a9, 0xd1000529, 0x3869694c, 0x3829696c, 0x17fffffc, 0xf9403829, 0xb40000c9, 0xd281802a, 0xf900050a, 0xf9403c2a, 0xf903450a, 0x14000019, 0xf9400109, 0xf100e0df, 0x54000283, 0xf942880a, 0xcb0a0063, 0xd283f64a, 0xf2b63f6a, 0xf2c0002a, 0x9b0a7c63, 0xd3459063, 0xaa098063, 0xd2800708, 0xd2800029, 0xa90024a8, 0xf90008a3, 0xa941a829, 0xa901a8a9, 0xa942a829, 0xa902a8a9, 0x9100e084, 0xf9000844, 0x14000003, 0x9100e3e1, 0x97fffeb3, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .x3 0),
   .ldr .W64 .X64 false .x5 (.Offset .x1 112),
   .moveWide .W64 .MOVZ .x6 1 0,
   .addSubShift .W64 .ADD .x5 .x6 .x5 .LSL 10,
   .stp .W64 .x5 .x4 (.Offset .sp 40),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .addSubImm .W64 .ADD .x2 .sp 56 false,
   .bl (70564),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .sp 56),
   .ldr .W64 .X64 false .x4 (.Offset .x2 16),
   .addSubImm .W64 .ADD .x5 .x4 24 false,
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0,
   .addSubShift .W64 .ADD .x5 .x2 .x5 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x1 16),
   .cbz .W64 true .x3 44,
   .addSubImm .W64 .SUBS .xzr .x6 32 false,
   .bCond .CC 220,
   .moveWide .W64 .MOVZ .x8 32 0,
   .moveWide .W64 .MOVZ .x9 9 0,
   .stp .W64 .x8 .x9 (.Offset .x5 0),
   .moveWide .W64 .MOVZ .x10 4 0,
   .stp .W64 .x7 .x10 (.Offset .x5 16),
   .addSubImm .W64 .ADD .x4 .x4 32 false,
   .str .X64 .x4 (.Offset .x2 16),
   .b 188,
   .addSubShift .W64 .ADD .x8 .x0 .x3 .LSL 0,
   .str .X64 .x7 (.Offset .x8 24),
   .ldp .W64 false .x9 .x10 (.Offset .x1 24),
   .stp .W64 .x9 .x10 (.Offset .x8 32),
   .ldp .W64 false .x9 .x10 (.Offset .x1 40),
   .stp .W64 .x9 .x10 (.Offset .x8 48),
   .ldr .W64 .X64 false .x9 (.Offset .x1 56),
   .str .X64 .x9 (.Offset .x8 72),
   .addSubImm .W64 .ADD .x10 .x1 64 false,
   .addSubImm .W64 .ADD .x11 .x8 80 false,
   .cbz .W64 false .x9 20,
   .addSubImm .W64 .SUB .x9 .x9 1 false,
   .ldr .W32 .B8 false .x12 (.RegOffset .x10 .x9 .UXTX 0),
   .str .B8 .x12 (.RegOffset .x11 .x9 .UXTX 0),
   .b (-16),
   .ldr .W64 .X64 false .x9 (.Offset .x1 112),
   .cbz .W64 false .x9 24,
   .moveWide .W64 .MOVZ .x10 3073 0,
   .str .X64 .x10 (.Offset .x8 8),
   .ldr .W64 .X64 false .x10 (.Offset .x1 120),
   .str .X64 .x10 (.Offset .x8 1672),
   .b 100,
   .ldr .W64 .X64 false .x9 (.Offset .x8 0),
   .addSubImm .W64 .SUBS .xzr .x6 56 false,
   .bCond .CC 80,
   .ldr .W64 .X64 false .x10 (.Offset .x0 1296),
   .addSubShift .W64 .SUB .x3 .x3 .x10 .LSL 0,
   .moveWide .W64 .MOVZ .x10 8114 0,
   .moveWide .W64 .MOVK .x10 45563 16,
   .moveWide .W64 .MOVK .x10 1 32,
   .dataProc3 .W64 .MADD .x3 .x3 .x10 .xzr,
   .bitfield .W64 .UBFM .x3 .x3 5 36,
   .logicalShift .W64 .ORR .x3 .x3 .x9 .LSL 32,
   .moveWide .W64 .MOVZ .x8 56 0,
   .moveWide .W64 .MOVZ .x9 1 0,
   .stp .W64 .x8 .x9 (.Offset .x5 0),
   .str .X64 .x3 (.Offset .x5 16),
   .ldp .W64 false .x9 .x10 (.Offset .x1 24),
   .stp .W64 .x9 .x10 (.Offset .x5 24),
   .ldp .W64 false .x9 .x10 (.Offset .x1 40),
   .stp .W64 .x9 .x10 (.Offset .x5 40),
   .addSubImm .W64 .ADD .x4 .x4 56 false,
   .str .X64 .x4 (.Offset .x2 16),
   .b 12,
   .addSubImm .W64 .ADD .x1 .sp 56 false,
   .bl (-1332),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 80),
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

end Libp2p.OnDial.ARM64
