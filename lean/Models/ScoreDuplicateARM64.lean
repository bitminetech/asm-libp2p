import Arm64.Trusted.ISA.Semantics
import Reference.ScoreDuplicate

namespace Libp2p.ScoreDuplicate.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf9400c23, 0x8b030003, 0xf9401864, 0xf9400025, 0xf9402066, 0xf100009f, 0x540003e0, 0xd3607cc6, 0xd360fcc6, 0xf100089f, 0x54000280, 0xf100049f, 0x540004a1, 0xf942a007, 0xd2803908, 0x9b081cc7, 0x8b070007, 0xf940d0e7, 0xf9401028, 0xf9401c69, 0xcb090108, 0xeb0800ff, 0x54000363, 0xf90017e5, 0xf9001be6, 0xd2800004, 0xf9001fe4, 0x9100a3e1, 0x97ffffa9, 0x14000014, 0xf90017e5, 0xf9001be6, 0xd2800024, 0xf9001fe4, 0x9100a3e1, 0x94000dda, 0x1400000d, 0xf9400827, 0xf10000ff, 0x54000141, 0xf9400427, 0xf10030ff, 0x540000e2, 0xd37ff8e7, 0x8b070067, 0x790090e5, 0xd2c00028, 0x8b0800c6, 0xf9002066, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x3 (.Offset .x1 24),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x3 48),
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .ldr .W64 .X64 false .x6 (.Offset .x3 64),
   .addSubImm .W64 .SUBS .xzr .x4 0 false,
   .bCond .EQ 124,
   .bitfield .W64 .UBFM .x6 .x6 32 31,
   .bitfield .W64 .UBFM .x6 .x6 32 63,
   .addSubImm .W64 .SUBS .xzr .x4 2 false,
   .bCond .EQ 80,
   .addSubImm .W64 .SUBS .xzr .x4 1 false,
   .bCond .NE 148,
   .ldr .W64 .X64 false .x7 (.Offset .x0 1344),
   .moveWide .W64 .MOVZ .x8 456 0,
   .dataProc3 .W64 .MADD .x7 .x6 .x8 .x7,
   .addSubShift .W64 .ADD .x7 .x0 .x7 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x7 416),
   .ldr .W64 .X64 false .x8 (.Offset .x1 32),
   .ldr .W64 .X64 false .x9 (.Offset .x3 56),
   .addSubShift .W64 .SUB .x8 .x8 .x9 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x8 .LSL 0,
   .bCond .CC 108,
   .str .X64 .x5 (.Offset .sp 40),
   .str .X64 .x6 (.Offset .sp 48),
   .moveWide .W64 .MOVZ .x4 0 0,
   .str .X64 .x4 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-348),
   .b 80,
   .str .X64 .x5 (.Offset .sp 40),
   .str .X64 .x6 (.Offset .sp 48),
   .moveWide .W64 .MOVZ .x4 1 0,
   .str .X64 .x4 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl 14184,
   .b 52,
   .ldr .W64 .X64 false .x7 (.Offset .x1 16),
   .addSubImm .W64 .SUBS .xzr .x7 0 false,
   .bCond .NE 40,
   .ldr .W64 .X64 false .x7 (.Offset .x1 8),
   .addSubImm .W64 .SUBS .xzr .x7 12 false,
   .bCond .CS 28,
   .bitfield .W64 .UBFM .x7 .x7 63 62,
   .addSubShift .W64 .ADD .x7 .x3 .x7 .LSL 0,
   .str .H16 .x5 (.Offset .x7 72),
   .moveWide .W64 .MOVZ .x8 1 32,
   .addSubShift .W64 .ADD .x6 .x6 .x8 .LSL 0,
   .str .X64 .x6 (.Offset .x3 64),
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

end Libp2p.ScoreDuplicate.ARM64
