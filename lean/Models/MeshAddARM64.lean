import Arm64.Trusted.ISA.Semantics
import Reference.MeshAdd

namespace Libp2p.MeshAdd.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xf9400022, 0xf9400423, 0xf9400824, 0xf942a405, 0x9b050c45, 0xf942a806, 0xd2800807, 0x9b0718a5, 0x8b050005, 0xf9429806, 0xd2801707, 0x9b071846, 0xf942a007, 0xd2803908, 0x9b081c67, 0x8b070008, 0xf94000a2, 0xb27f0042, 0xf9409103, 0x91000463, 0xf90000a2, 0xf90004a4, 0xf9009103, 0xf9001426, 0xf9001827, 0x97fff625, 0xa8c17bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x2 (.Offset .x1 0),
   .ldr .W64 .X64 false .x3 (.Offset .x1 8),
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .ldr .W64 .X64 false .x5 (.Offset .x0 1352),
   .dataProc3 .W64 .MADD .x5 .x2 .x5 .x3,
   .ldr .W64 .X64 false .x6 (.Offset .x0 1360),
   .moveWide .W64 .MOVZ .x7 64 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x7 .x6,
   .addSubShift .W64 .ADD .x5 .x0 .x5 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x0 1328),
   .moveWide .W64 .MOVZ .x7 184 0,
   .dataProc3 .W64 .MADD .x6 .x2 .x7 .x6,
   .ldr .W64 .X64 false .x7 (.Offset .x0 1344),
   .moveWide .W64 .MOVZ .x8 456 0,
   .dataProc3 .W64 .MADD .x7 .x3 .x8 .x7,
   .addSubShift .W64 .ADD .x8 .x0 .x7 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x5 0),
   .logicalImm .W64 .ORR .x2 .x2 2,
   .ldr .W64 .X64 false .x3 (.Offset .x8 288),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .str .X64 .x2 (.Offset .x5 0),
   .str .X64 .x4 (.Offset .x5 8),
   .str .X64 .x3 (.Offset .x8 288),
   .str .X64 .x6 (.Offset .x1 40),
   .str .X64 .x7 (.Offset .x1 48),
   .bl (-10092),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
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

end Libp2p.MeshAdd.ARM64
