import Arm64.Trusted.ISA.Semantics
import Reference.PruneTo

namespace Libp2p.PruneTo.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b97bfd, 0x910003fd, 0xf9000be0, 0xf9400022, 0xf9400423, 0xf9400824, 0xf942a405, 0x9b050c45, 0xf942a806, 0xd2800807, 0x9b0718a5, 0x8b050005, 0xf9429806, 0xd2801707, 0x9b071846, 0xf942a007, 0xd2803908, 0x9b081c67, 0xf9400c28, 0xf94008a2, 0x8b080084, 0xeb04005f, 0x9a848042, 0xf90008a2, 0xf90027e6, 0xf9002be7, 0xf9000fe8, 0x910063e0, 0x910183e1, 0x97ffffd3, 0xf9400be0, 0x910083e1, 0x97fff934, 0xa8c77bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-112)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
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
   .ldr .W64 .X64 false .x8 (.Offset .x1 24),
   .ldr .W64 .X64 false .x2 (.Offset .x5 16),
   .addSubShift .W64 .ADD .x4 .x4 .x8 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x4 .LSL 0,
   .condSelect .W64 .CSEL .x2 .x2 .x4 .HI,
   .str .X64 .x2 (.Offset .x5 16),
   .str .X64 .x6 (.Offset .sp 72),
   .str .X64 .x7 (.Offset .sp 80),
   .str .X64 .x8 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x0 .sp 24 false,
   .addSubImm .W64 .ADD .x1 .sp 96 false,
   .bl (-180),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 32 false,
   .bl (-6960),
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

end Libp2p.PruneTo.ARM64
