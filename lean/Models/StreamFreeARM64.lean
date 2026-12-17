import Arm64.Trusted.ISA.Semantics
import Reference.StreamFree

namespace Libp2p.StreamFree.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd, 0x910003fd, 0xf9000be0, 0xf9000fe1, 0x97ffbd60, 0xf9400be0, 0xf9400fe1, 0x91002021, 0x97ff9ab8, 0xf9400be0, 0xf9400fe1, 0x91004021, 0x97ff9ab4, 0xf9400be0, 0xf9400fe1, 0xf9400022, 0x8b020002, 0xf9402023, 0xf9000c43, 0xf9402423, 0xf9003043, 0xf9402823, 0xf9003443, 0xf9402c23, 0xf9000043, 0xf9401422, 0x8b020002, 0xf9403023, 0xf9000043, 0xf9401822, 0xb4000082, 0x8b020002, 0xf9403423, 0xf9000043, 0xf9401022, 0x8b020002, 0xf9403823, 0xd1000463, 0xf902fc43, 0xf9400c24, 0x92800005, 0xf9403c23, 0xeb04007f, 0x9a8300a3, 0xf9030443, 0xf9404023, 0xeb04007f, 0x9a8300a3, 0xf902dc43, 0xf9401c22, 0xb40001e2, 0x8b020002, 0xf9404423, 0xeb04007f, 0x9a8300a3, 0xf9002843, 0xf9404c23, 0x928001c6, 0x8a060066, 0x9a8300c3, 0xf9002443, 0xf9404823, 0xeb04007f, 0x9a8300a3, 0xf9002c43, 0xd2800000, 0xa8c27bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .bl (-68224),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x1 .x1 8 false,
   .bl (-103712),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x1 .x1 16 false,
   .bl (-103728),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 64),
   .str .X64 .x3 (.Offset .x2 24),
   .ldr .W64 .X64 false .x3 (.Offset .x1 72),
   .str .X64 .x3 (.Offset .x2 96),
   .ldr .W64 .X64 false .x3 (.Offset .x1 80),
   .str .X64 .x3 (.Offset .x2 104),
   .ldr .W64 .X64 false .x3 (.Offset .x1 88),
   .str .X64 .x3 (.Offset .x2 0),
   .ldr .W64 .X64 false .x2 (.Offset .x1 40),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 96),
   .str .X64 .x3 (.Offset .x2 0),
   .ldr .W64 .X64 false .x2 (.Offset .x1 48),
   .cbz .W64 false .x2 16,
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 104),
   .str .X64 .x3 (.Offset .x2 0),
   .ldr .W64 .X64 false .x2 (.Offset .x1 32),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 112),
   .addSubImm .W64 .SUB .x3 .x3 1 false,
   .str .X64 .x3 (.Offset .x2 1528),
   .ldr .W64 .X64 false .x4 (.Offset .x1 24),
   .moveWide .W64 .MOVN .x5 0 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 120),
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .condSelect .W64 .CSEL .x3 .x5 .x3 .EQ,
   .str .X64 .x3 (.Offset .x2 1544),
   .ldr .W64 .X64 false .x3 (.Offset .x1 128),
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .condSelect .W64 .CSEL .x3 .x5 .x3 .EQ,
   .str .X64 .x3 (.Offset .x2 1464),
   .ldr .W64 .X64 false .x2 (.Offset .x1 56),
   .cbz .W64 false .x2 60,
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 136),
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .condSelect .W64 .CSEL .x3 .x5 .x3 .EQ,
   .str .X64 .x3 (.Offset .x2 80),
   .ldr .W64 .X64 false .x3 (.Offset .x1 152),
   .moveWide .W64 .MOVN .x6 14 0,
   .logicalShift .W64 .AND .x6 .x3 .x6 .LSL 0,
   .condSelect .W64 .CSEL .x3 .x6 .x3 .EQ,
   .str .X64 .x3 (.Offset .x2 72),
   .ldr .W64 .X64 false .x3 (.Offset .x1 144),
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .condSelect .W64 .CSEL .x3 .x5 .x3 .EQ,
   .str .X64 .x3 (.Offset .x2 88),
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

end Libp2p.StreamFree.ARM64
