import Arm64.Trusted.ISA.Semantics
import Reference.OnPartialSend

namespace Libp2p.OnPartialSend.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0xf9426003, 0xb40006a3, 0xf9408823, 0xd3607c64, 0xd360fc84, 0xf9429c05, 0xeb05009f, 0x540005e2, 0xf9429805, 0xd2801706, 0x9b061485, 0x8b050007, 0xf94000e8, 0xd360fc63, 0xd2c00026, 0x8b060063, 0xeb03011f, 0x540004a1, 0xf94024e8, 0x927a0108, 0xb4000448, 0xf90017e4, 0xf9001fe5, 0xf9408c23, 0xb40002a3, 0x9100c3e2, 0x97ffe9e6, 0xf9401be3, 0x92800004, 0xeb04007f, 0x540001e0, 0xf9400be0, 0xf94017e4, 0xf942a405, 0x9b050c83, 0xf942a805, 0xd2800806, 0x9b061463, 0x8b030003, 0xf9400063, 0x927d0063, 0xb4000083, 0xf9400fe1, 0x91070021, 0x14000005, 0xf9400fe1, 0xf9409023, 0xb40000e3, 0x9104a021, 0xf9401fe3, 0xf9001423, 0xf9400be0, 0xf94013e2, 0x94001a53, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x0 1216),
   .cbz .W64 false .x3 212,
   .ldr .W64 .X64 false .x3 (.Offset .x1 272),
   .bitfield .W64 .UBFM .x4 .x3 32 31,
   .bitfield .W64 .UBFM .x4 .x4 32 63,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1336),
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .CS 188,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1328),
   .moveWide .W64 .MOVZ .x6 184 0,
   .dataProc3 .W64 .MADD .x5 .x4 .x6 .x5,
   .addSubShift .W64 .ADD .x7 .x0 .x5 .LSL 0,
   .ldr .W64 .X64 false .x8 (.Offset .x7 0),
   .bitfield .W64 .UBFM .x3 .x3 32 63,
   .moveWide .W64 .MOVZ .x6 1 32,
   .addSubShift .W64 .ADD .x3 .x3 .x6 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x8 .x3 .LSL 0,
   .bCond .NE 148,
   .ldr .W64 .X64 false .x8 (.Offset .x7 72),
   .logicalImm .W64 .AND .x8 .x8 64,
   .cbz .W64 false .x8 136,
   .str .X64 .x4 (.Offset .sp 40),
   .str .X64 .x5 (.Offset .sp 56),
   .ldr .W64 .X64 false .x3 (.Offset .x1 280),
   .cbz .W64 false .x3 84,
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-22632),
   .ldr .W64 .X64 false .x3 (.Offset .sp 48),
   .moveWide .W64 .MOVN .x4 0 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .EQ 60,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .ldr .W64 .X64 false .x5 (.Offset .x0 1352),
   .dataProc3 .W64 .MADD .x3 .x4 .x5 .x3,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1360),
   .moveWide .W64 .MOVZ .x6 64 0,
   .dataProc3 .W64 .MADD .x3 .x3 .x6 .x5,
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x3 0),
   .logicalImm .W64 .AND .x3 .x3 8,
   .cbz .W64 false .x3 16,
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x1 .x1 448 false,
   .b 20,
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .x1 288),
   .cbz .W64 false .x3 28,
   .addSubImm .W64 .ADD .x1 .x1 296 false,
   .ldr .W64 .X64 false .x3 (.Offset .sp 56),
   .str .X64 .x3 (.Offset .x1 40),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .bl 26956,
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

end Libp2p.OnPartialSend.ARM64
