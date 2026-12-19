import Arm64.Trusted.ISA.Semantics
import Reference.FanoutMaintain
import Models.HeapFreeARM64Contract

namespace Libp2p.FanoutMaintain.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9ba7bfd,0x910003fd,0xa90107e0,0xa9020fe2,0xa90317e4,0xf9400046,0xf9401847,0xa9041fe6,0xf9401446,0xf9409887,0xcb0700c6,0xf9401c47,0xeb0600ff,0x54000162,0xf900005f,0xf90027ff,0xf9400486,0xf9409c87,0xaa0700c6,0xf9409087,0xaa0700c6,0xb5000086,0xf900009f,0x14000002,0x97fff8d0,0xa94107e0,0xa9420fe2,0xf9401be4,0xf9400045,0xf9009485,0xf9400446,0xf94023e7,0xaa0103e8,0xb40000e7,0xf9400109,0x927df929,0xf9000109,0x8b060108,0xd10004e7,0x17fffffa,0xd2800007,0xeb0500ff,0x54000102,0xb8677868,0x9b060508,0xf9400109,0xb27e0129,0xf9000109,0x910004e7,0x17fffff8,0xf94027e6,0xeb0600bf,0x54000482,0xcb0500c6,0xf90027e6,0xf94023e6,0xf9000046,0xd2800086,0xa901185f,0x97fff8ad,0xa94203e1,0xf9400023,0xa9050fff,0x910143e1,0xf9401fe2,0x97ffc193,0xa94107e0,0xa9420fe2,0xf9401be4,0xf94027e5,0xf9402fe6,0xeb0500df,0x54000042,0xaa0603e5,0xf9409486,0x8b0500c6,0xf9009486,0xf9400446,0xd2800007,0xeb0500ff,0x54000102,0xb8677868,0x9b060508,0xf9400109,0xb27e0129,0xf9000109,0x910004e7,0x17fffff8,0xd2800000,0xa8c67bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .stp .W64 .x2 .x3 (.Offset .sp 32),
   .stp .W64 .x4 .x5 (.Offset .sp 48),
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .ldr .W64 .X64 false .x7 (.Offset .x2 48),
   .stp .W64 .x6 .x7 (.Offset .sp 64),
   .ldr .W64 .X64 false .x6 (.Offset .x2 40),
   .ldr .W64 .X64 false .x7 (.Offset .x4 304),
   .addSubShift .W64 .SUB .x6 .x6 .x7 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x2 56),
   .addSubShift .W64 .SUBS .xzr .x7 .x6 .LSL 0,
   .bCond .CS (44),
   .str .W64 .xzr (.Offset .x2 0),
   .str .W64 .xzr (.Offset .sp 72),
   .ldr .W64 .X64 false .x6 (.Offset .x4 8),
   .ldr .W64 .X64 false .x7 (.Offset .x4 312),
   .logicalShift .W64 .ORR .x6 .x6 .x7 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x4 288),
   .logicalShift .W64 .ORR .x6 .x6 .x7 .LSL 0,
   .cbz .W64 true .x6 16,
   .str .W64 .xzr (.Offset .x4 0),
   .b (8),
   .bl (-7360),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldp .W64 false .x2 .x3 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .ldr .W64 .X64 false .x5 (.Offset .x2 0),
   .str .W64 .x5 (.Offset .x4 296),
   .ldr .W64 .X64 false .x6 (.Offset .x2 8),
   .ldr .W64 .X64 false .x7 (.Offset .sp 64),
   .logicalShift .W64 .ORR .x8 .xzr .x1 .LSL 0,
   .cbz .W64 false .x7 28,
   .ldr .W64 .X64 false .x9 (.Offset .x8 0),
   .logicalImm .W64 .AND .x9 .x9 18446744073709551611,
   .str .W64 .x9 (.Offset .x8 0),
   .addSubShift .W64 .ADD .x8 .x8 .x6 .LSL 0,
   .addSubImm .W64 .SUB .x7 .x7 1 false,
   .b (-24),
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x5 .LSL 0,
   .bCond .CS (32),
   .ldr .W32 .W32 false .x8 (.RegOffset .x3 .x7 .UXTX 2),
   .dataProc3 .W64 .MADD .x8 .x8 .x6 .x1,
   .ldr .W64 .X64 false .x9 (.Offset .x8 0),
   .logicalImm .W64 .ORR .x9 .x9 4,
   .str .W64 .x9 (.Offset .x8 0),
   .addSubImm .W64 .ADD .x7 .x7 1 false,
   .b (-32),
   .ldr .W64 .X64 false .x6 (.Offset .sp 72),
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .CS (144),
   .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0,
   .str .W64 .x6 (.Offset .sp 72),
   .ldr .W64 .X64 false .x6 (.Offset .sp 64),
   .str .W64 .x6 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x6 4 0,
   .stp .W64 .xzr .x6 (.Offset .x2 16),
   .bl (-7500),
   .ldp .W64 false .x1 .x0 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .stp .W64 .xzr .x3 (.Offset .sp 80),
   .addSubImm .W64 .ADD .x1 .sp 80 false,
   .ldr .W64 .X64 false .x2 (.Offset .sp 56),
   .bl (-63924),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldp .W64 false .x2 .x3 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .ldr .W64 .X64 false .x5 (.Offset .sp 72),
   .ldr .W64 .X64 false .x6 (.Offset .sp 88),
   .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0,
   .bCond .CS (8),
   .logicalShift .W64 .ORR .x5 .xzr .x6 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x4 296),
   .addSubShift .W64 .ADD .x6 .x6 .x5 .LSL 0,
   .str .W64 .x6 (.Offset .x4 296),
   .ldr .W64 .X64 false .x6 (.Offset .x2 8),
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x5 .LSL 0,
   .bCond .CS (32),
   .ldr .W32 .W32 false .x8 (.RegOffset .x3 .x7 .UXTX 2),
   .dataProc3 .W64 .MADD .x8 .x8 .x6 .x1,
   .ldr .W64 .X64 false .x9 (.Offset .x8 0),
   .logicalImm .W64 .ORR .x9 .x9 4,
   .str .W64 .x9 (.Offset .x8 0),
   .addSubImm .W64 .ADD .x7 .x7 1 false,
   .b (-32),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 96),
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

end Libp2p.FanoutMaintain.ARM64
