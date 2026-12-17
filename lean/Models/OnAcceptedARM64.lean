import Arm64.Trusted.ISA.Semantics
import Reference.OnAccepted

namespace Libp2p.OnAccepted.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0xf9400064, 0xa90293ff, 0x9100a3e1, 0x9100e3e2, 0x94000c0c, 0xa94107e0, 0xf94013e2, 0xf9401fe3, 0xf9400844, 0x91006085, 0xf9400046, 0xcb0500c6, 0x8b050045, 0xf9400827, 0xb5000143, 0xf10060df, 0x54000483, 0xd2800308, 0xd2800069, 0xa90024a8, 0xf90008a7, 0x91006084, 0xf9000844, 0x1400001d, 0x8b030008, 0xa941a829, 0xa9022909, 0xa942a829, 0xa9032909, 0xf9400109, 0xd280004a, 0x8b0a812a, 0xf900010a, 0xf10080df, 0x54000203, 0xf942880a, 0xcb0a0063, 0xd283f64a, 0xf2b63f6a, 0xf2c0002a, 0x9b0a7c63, 0xd3459063, 0xaa098063, 0xd2800408, 0xd2800049, 0xa90024a8, 0xa9010ca7, 0x91008084, 0xf9000844, 0x14000003, 0x9100e3e1, 0x97ffc5e9, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .x3 0),
   .stp .W64 .xzr .x4 (.Offset .sp 40),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .addSubImm .W64 .ADD .x2 .sp 56 false,
   .bl (12336),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .sp 56),
   .ldr .W64 .X64 false .x4 (.Offset .x2 16),
   .addSubImm .W64 .ADD .x5 .x4 24 false,
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0,
   .addSubShift .W64 .ADD .x5 .x2 .x5 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x1 16),
   .cbz .W64 true .x3 40,
   .addSubImm .W64 .SUBS .xzr .x6 24 false,
   .bCond .CC 144,
   .moveWide .W64 .MOVZ .x8 24 0,
   .moveWide .W64 .MOVZ .x9 3 0,
   .stp .W64 .x8 .x9 (.Offset .x5 0),
   .str .X64 .x7 (.Offset .x5 16),
   .addSubImm .W64 .ADD .x4 .x4 24 false,
   .str .X64 .x4 (.Offset .x2 16),
   .b 116,
   .addSubShift .W64 .ADD .x8 .x0 .x3 .LSL 0,
   .ldp .W64 false .x9 .x10 (.Offset .x1 24),
   .stp .W64 .x9 .x10 (.Offset .x8 32),
   .ldp .W64 false .x9 .x10 (.Offset .x1 40),
   .stp .W64 .x9 .x10 (.Offset .x8 48),
   .ldr .W64 .X64 false .x9 (.Offset .x8 0),
   .moveWide .W64 .MOVZ .x10 2 0,
   .addSubShift .W64 .ADD .x10 .x9 .x10 .LSL 32,
   .str .X64 .x10 (.Offset .x8 0),
   .addSubImm .W64 .SUBS .xzr .x6 32 false,
   .bCond .CC 64,
   .ldr .W64 .X64 false .x10 (.Offset .x0 1296),
   .addSubShift .W64 .SUB .x3 .x3 .x10 .LSL 0,
   .moveWide .W64 .MOVZ .x10 8114 0,
   .moveWide .W64 .MOVK .x10 45563 16,
   .moveWide .W64 .MOVK .x10 1 32,
   .dataProc3 .W64 .MADD .x3 .x3 .x10 .xzr,
   .bitfield .W64 .UBFM .x3 .x3 5 36,
   .logicalShift .W64 .ORR .x3 .x3 .x9 .LSL 32,
   .moveWide .W64 .MOVZ .x8 32 0,
   .moveWide .W64 .MOVZ .x9 2 0,
   .stp .W64 .x8 .x9 (.Offset .x5 0),
   .stp .W64 .x7 .x3 (.Offset .x5 16),
   .addSubImm .W64 .ADD .x4 .x4 32 false,
   .str .X64 .x4 (.Offset .x2 16),
   .b 12,
   .addSubImm .W64 .ADD .x1 .sp 56 false,
   .bl (-59484),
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

end Libp2p.OnAccepted.ARM64
