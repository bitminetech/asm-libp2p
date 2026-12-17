import Arm64.Trusted.ISA.Semantics
import Reference.McPut

namespace Libp2p.McPut.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd, 0x910003fd, 0xf9000be0, 0xf9000fe1, 0xf9430804, 0xf942bc05, 0xeb05009f, 0x54000063, 0x91008021, 0x97ffffdf, 0xf9400be0, 0xf9400fe1, 0xf9400024, 0x8b040000, 0x91002021, 0x97fffe05, 0xf9400be0, 0xf9400fe1, 0xf9400c23, 0xf9402024, 0x8b040004, 0xf9402425, 0xf9000085, 0xf9402825, 0xf9000485, 0xf9402c25, 0xf9000885, 0xf9403025, 0xf9000c85, 0xf9403425, 0xf9001085, 0xf9403825, 0xf9001485, 0xf9403c25, 0xf9001885, 0xf9404025, 0xf9001c85, 0xf9404425, 0xf9002085, 0xd2800025, 0xf9002485, 0xf9401c25, 0x8b050085, 0x91014084, 0xf900009f, 0x91002084, 0xeb05009f, 0x54ffffa1, 0xf942bc04, 0x91000463, 0xeb04007f, 0x54000043, 0xd2800003, 0xf9030403, 0xf9430804, 0x91000484, 0xf9030804, 0xd2800000, 0xa8c27bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1552),
   .ldr .W64 .X64 false .x5 (.Offset .x0 1400),
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .CC 12,
   .addSubImm .W64 .ADD .x1 .x1 32 false,
   .bl (-132),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x0 .x0 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x1 8 false,
   .bl (-2028),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .x1 24),
   .ldr .W64 .X64 false .x4 (.Offset .x1 64),
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x1 72),
   .str .X64 .x5 (.Offset .x4 0),
   .ldr .W64 .X64 false .x5 (.Offset .x1 80),
   .str .X64 .x5 (.Offset .x4 8),
   .ldr .W64 .X64 false .x5 (.Offset .x1 88),
   .str .X64 .x5 (.Offset .x4 16),
   .ldr .W64 .X64 false .x5 (.Offset .x1 96),
   .str .X64 .x5 (.Offset .x4 24),
   .ldr .W64 .X64 false .x5 (.Offset .x1 104),
   .str .X64 .x5 (.Offset .x4 32),
   .ldr .W64 .X64 false .x5 (.Offset .x1 112),
   .str .X64 .x5 (.Offset .x4 40),
   .ldr .W64 .X64 false .x5 (.Offset .x1 120),
   .str .X64 .x5 (.Offset .x4 48),
   .ldr .W64 .X64 false .x5 (.Offset .x1 128),
   .str .X64 .x5 (.Offset .x4 56),
   .ldr .W64 .X64 false .x5 (.Offset .x1 136),
   .str .X64 .x5 (.Offset .x4 64),
   .moveWide .W64 .MOVZ .x5 1 0,
   .str .X64 .x5 (.Offset .x4 72),
   .ldr .W64 .X64 false .x5 (.Offset .x1 56),
   .addSubShift .W64 .ADD .x5 .x4 .x5 .LSL 0,
   .addSubImm .W64 .ADD .x4 .x4 80 false,
   .str .X64 .xzr (.Offset .x4 0),
   .addSubImm .W64 .ADD .x4 .x4 8 false,
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .NE (-12),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1400),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .CC 8,
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .x0 1544),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1552),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .str .X64 .x4 (.Offset .x0 1552),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32),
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

end Libp2p.McPut.ARM64
