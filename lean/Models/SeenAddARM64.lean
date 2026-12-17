import Arm64.Trusted.ISA.Semantics
import Reference.SeenAdd

namespace Libp2p.SeenAdd.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bd7bfd, 0x910003fd, 0xf9000be0, 0xf9000fe1, 0xf90013e2, 0xf9430004, 0xf942b005, 0xeb05009f, 0x54000103, 0x91180003, 0xf942ac02, 0x8b020002, 0xf9400024, 0x8b040000, 0x91008021, 0x94002d01, 0xf9400be0, 0xf9400fe1, 0xf9400024, 0x8b040000, 0x91002021, 0x97ffff37, 0xf9400be0, 0xf9400fe1, 0xf94013e2, 0xf9400c23, 0xf9000043, 0xf942ac04, 0xd2800c05, 0x9b051064, 0x8b040004, 0xf9401c25, 0xf9000085, 0xf9402025, 0xf9000485, 0xf9402425, 0xf9000885, 0xf9402825, 0xf9000c85, 0xf9402c25, 0xf9001085, 0xf9403025, 0xf9001485, 0xf9403425, 0xf9001885, 0xf9403825, 0xf9002085, 0xf9001c9f, 0xf900249f, 0xf900289f, 0xf9002c9f, 0xf942b004, 0x91000463, 0xeb04007f, 0x54000043, 0xd2800003, 0xf902fc03, 0xf9430004, 0x91000484, 0xf9030004, 0xd2800000, 0xa8c37bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1536),
   .ldr .W64 .X64 false .x5 (.Offset .x0 1376),
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .CC 32,
   .addSubImm .W64 .ADD .x3 .x0 1536 false,
   .ldr .W64 .X64 false .x2 (.Offset .x0 1368),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x0 .x0 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x1 32 false,
   .bl (46084),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x0 .x0 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x1 8 false,
   .bl (-804),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 24),
   .str .X64 .x3 (.Offset .x2 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1368),
   .moveWide .W64 .MOVZ .x5 96 0,
   .dataProc3 .W64 .MADD .x4 .x3 .x5 .x4,
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x1 56),
   .str .X64 .x5 (.Offset .x4 0),
   .ldr .W64 .X64 false .x5 (.Offset .x1 64),
   .str .X64 .x5 (.Offset .x4 8),
   .ldr .W64 .X64 false .x5 (.Offset .x1 72),
   .str .X64 .x5 (.Offset .x4 16),
   .ldr .W64 .X64 false .x5 (.Offset .x1 80),
   .str .X64 .x5 (.Offset .x4 24),
   .ldr .W64 .X64 false .x5 (.Offset .x1 88),
   .str .X64 .x5 (.Offset .x4 32),
   .ldr .W64 .X64 false .x5 (.Offset .x1 96),
   .str .X64 .x5 (.Offset .x4 40),
   .ldr .W64 .X64 false .x5 (.Offset .x1 104),
   .str .X64 .x5 (.Offset .x4 48),
   .ldr .W64 .X64 false .x5 (.Offset .x1 112),
   .str .X64 .x5 (.Offset .x4 64),
   .str .X64 .xzr (.Offset .x4 56),
   .str .X64 .xzr (.Offset .x4 72),
   .str .X64 .xzr (.Offset .x4 80),
   .str .X64 .xzr (.Offset .x4 88),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1376),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .CC 8,
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .x0 1528),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1536),
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .str .X64 .x4 (.Offset .x0 1536),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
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

end Libp2p.SeenAdd.ARM64
