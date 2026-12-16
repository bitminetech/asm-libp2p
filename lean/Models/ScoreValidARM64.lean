import Arm64.Trusted.ISA.Semantics
import Reference.ScoreValid

namespace Libp2p.ScoreValid.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xf9000be0, 0xf9400023, 0xf9400424, 0x91005822, 0xf9001be3, 0xd2800025, 0xf9001fe5, 0xb40001c4, 0x79400045, 0x91000842, 0xd1000484, 0xf9000fe2, 0xf90013e4, 0xf90017e5, 0xf9400be0, 0x9100a3e1, 0x97fff4ce, 0xf9400fe2, 0xf94013e4, 0xf9001fff, 0x17fffff3, 0xd2800000, 0xa8c47bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .addSubImm .W64 .ADD .x2 .x1 22 false,
   .str .X64 .x3 (.Offset .sp 48),
   .moveWide .W64 .MOVZ .x5 1 0,
   .str .X64 .x5 (.Offset .sp 56),
   .cbz .W64 false .x4 56,
   .ldr .W32 .H16 false .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 2 false,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .str .X64 .x2 (.Offset .sp 24),
   .str .X64 .x4 (.Offset .sp 32),
   .str .X64 .x5 (.Offset .sp 40),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-11464),
   .ldr .W64 .X64 false .x2 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .sp 32),
   .str .X64 .xzr (.Offset .sp 56),
   .b (-52),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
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

end Libp2p.ScoreValid.ARM64
