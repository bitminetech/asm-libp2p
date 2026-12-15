import Arm64.Trusted.ISA.Semantics
import Reference.McDropTail

namespace Libp2p.McDropTail.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd, 0x910003fd, 0xf9430802, 0xb5000062, 0xd2800000, 0x14000010, 0xa90107e0, 0x97ffcfd5, 0xa94107e0, 0xf9401022, 0x8b020002, 0xf900245f, 0xf9430802, 0xd1000442, 0xf9030802, 0xf942b802, 0x8b020002, 0xf942c003, 0x8b030000, 0x91002021, 0x97fffe30, 0xa8c27bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x2 (.Offset .x0 1552),
   .cbz .W64 true .x2 12,
   .moveWide .W64 .MOVZ .x0 0 0,
   .b 64,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .bl (-49324),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x2 (.Offset .x1 32),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .str .X64 .xzr (.Offset .x2 72),
   .ldr .W64 .X64 false .x2 (.Offset .x0 1552),
   .addSubImm .W64 .SUB .x2 .x2 1 false,
   .str .X64 .x2 (.Offset .x0 1552),
   .ldr .W64 .X64 false .x2 (.Offset .x0 1392),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x0 1408),
   .addSubShift .W64 .ADD .x0 .x0 .x3 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x1 8 false,
   .bl (-1856),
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

end Libp2p.McDropTail.ARM64
