import Arm64.Trusted.ISA.Semantics
import Reference.GSAnnounce

namespace Libp2p.GSAnnounce.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b87bfd, 0x910003fd, 0xf9000be0, 0xf90017e1, 0xf9400424, 0xf9400022, 0xb4000364, 0xf9002fe2, 0xf9400be0, 0x8b020000, 0x9102e042, 0xd1000484, 0xf9000fe2, 0xf90013e4, 0xf9400823, 0xf90033e3, 0xf9400c23, 0xf90037e3, 0xf9401023, 0xf9003be3, 0xf9401423, 0xf9003fe3, 0x9100c3e1, 0x97fff745, 0xf9401be3, 0xb4000083, 0xf9400be0, 0x9100c3e1, 0x97fffbf8, 0xf9400fe2, 0xf94013e4, 0xf94017e1, 0x17ffffe6, 0xd2800000, 0xa8c87bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 40),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .ldr .W64 .X64 false .x2 (.Offset .x1 0),
   .cbz .W64 false .x4 108,
   .str .X64 .x2 (.Offset .sp 88),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x0 .x0 .x2 .LSL 0,
   .addSubImm .W64 .ADD .x2 .x2 184 false,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .str .X64 .x2 (.Offset .sp 24),
   .str .X64 .x4 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 16),
   .str .X64 .x3 (.Offset .sp 96),
   .ldr .W64 .X64 false .x3 (.Offset .x1 24),
   .str .X64 .x3 (.Offset .sp 104),
   .ldr .W64 .X64 false .x3 (.Offset .x1 32),
   .str .X64 .x3 (.Offset .sp 112),
   .ldr .W64 .X64 false .x3 (.Offset .x1 40),
   .str .X64 .x3 (.Offset .sp 120),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-8940),
   .ldr .W64 .X64 false .x3 (.Offset .sp 48),
   .cbz .W64 false .x3 16,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-4128),
   .ldr .W64 .X64 false .x2 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .sp 32),
   .ldr .W64 .X64 false .x1 (.Offset .sp 40),
   .b (-104),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 128),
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

end Libp2p.GSAnnounce.ARM64
