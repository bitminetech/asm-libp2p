import Arm64.Trusted.ISA.Semantics
import Reference.AddFromList

namespace Libp2p.AddFromList.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b97bfd, 0x910003fd, 0xf9000be0, 0xf90017e1, 0xf9400424, 0xb4000244, 0xb9400045, 0x91001042, 0xd1000484, 0xf9000fe2, 0xf90013e4, 0xf9001be5, 0xf9400023, 0xf9001fe3, 0xf9400823, 0xf90023e3, 0xf9400be0, 0x9100c3e1, 0x97ffe476, 0xf9400fe2, 0xf94013e4, 0xf94017e1, 0x17ffffef, 0xd2800000, 0xa8c77bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-112)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 40),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .cbz .W64 false .x4 72,
   .ldr .W32 .W32 false .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 4 false,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .str .X64 .x2 (.Offset .sp 24),
   .str .X64 .x4 (.Offset .sp 32),
   .str .X64 .x5 (.Offset .sp 48),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .str .X64 .x3 (.Offset .sp 56),
   .ldr .W64 .X64 false .x3 (.Offset .x1 16),
   .str .X64 .x3 (.Offset .sp 64),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-28200),
   .ldr .W64 .X64 false .x2 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .sp 32),
   .ldr .W64 .X64 false .x1 (.Offset .sp 40),
   .b (-68),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 112),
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

end Libp2p.AddFromList.ARM64
