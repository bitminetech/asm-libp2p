import Arm64.Trusted.ISA.Semantics
import Reference.OnPartialScore

namespace Libp2p.OnPartialScore.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf9408823, 0xd3607c64, 0xd360fc84, 0xf9429c05, 0xeb05009f, 0x540003a2, 0xf9429805, 0xd2801706, 0x9b061485, 0x8b050005, 0xf94000a5, 0xd360fc63, 0xd2c00026, 0x8b060063, 0xeb0300bf, 0x54000261, 0xf90017e4, 0x9100c3e2, 0x97ffd7cf, 0xf9401be3, 0x92800004, 0xeb04007f, 0x54000180, 0xf9400be0, 0xf9400fe3, 0xf9408c63, 0xd2800024, 0xf9001fe4, 0x9100a3e1, 0xf100047f, 0x54000061, 0x97fff38e, 0x14000002, 0x940001c4, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x3 (.Offset .x1 272),
   .bitfield .W64 .UBFM .x4 .x3 32 31,
   .bitfield .W64 .UBFM .x4 .x4 32 63,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1336),
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .CS 116,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1328),
   .moveWide .W64 .MOVZ .x6 184 0,
   .dataProc3 .W64 .MADD .x5 .x4 .x6 .x5,
   .addSubShift .W64 .ADD .x5 .x0 .x5 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x5 0),
   .bitfield .W64 .UBFM .x3 .x3 32 63,
   .moveWide .W64 .MOVZ .x6 1 32,
   .addSubShift .W64 .ADD .x3 .x3 .x6 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x5 .x3 .LSL 0,
   .bCond .NE 76,
   .str .X64 .x4 (.Offset .sp 40),
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-41156),
   .ldr .W64 .X64 false .x3 (.Offset .sp 48),
   .moveWide .W64 .MOVN .x4 0 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .EQ 48,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x3 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .x3 280),
   .moveWide .W64 .MOVZ .x4 1 0,
   .str .X64 .x4 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .addSubImm .W64 .SUBS .xzr .x3 1 false,
   .bCond .NE 12,
   .bl (-12744),
   .b 8,
   .bl 1808,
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

end Libp2p.OnPartialScore.ARM64
