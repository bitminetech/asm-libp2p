import Arm64.Trusted.ISA.Semantics
import Reference.ChunkTake
import Models.HeapFreeARM64Contract

namespace Libp2p.ChunkTake.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9400023,0x8b030004,0xf9400485,0xf9400886,0xcb0600a7,0xf9400428,0xeb0800ff,0x54000043,0xaa0803e7,0xf9400c28,0x8b080042,0x91006083,0x8b060063,0xaa0703e8,0xb40000e8,0x39400069,0x39000049,0x91000463,0x91000442,0xd1000508,0x17fffffa,0xf9400822,0x8b020002,0xf9403443,0xcb070063,0x8b0700c6,0xf9000427,0xf9000886,0xf9003443,0xeb0500df,0x54000060,0xd2800000,0x14000007,0xf9400083,0xf9002c43,0xb100047f,0x54000041,0xf9003043,0x97ffd744,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x4 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 8),
   .ldr .W64 .X64 false .x6 (.Offset .x4 16),
   .addSubShift .W64 .SUB .x7 .x5 .x6 .LSL 0,
   .ldr .W64 .X64 false .x8 (.Offset .x1 8),
   .addSubShift .W64 .SUBS .xzr .x7 .x8 .LSL 0,
   .bCond .CC 8,
   .logicalShift .W64 .ORR .x7 .xzr .x8 .LSL 0,
   .ldr .W64 .X64 false .x8 (.Offset .x1 24),
   .addSubShift .W64 .ADD .x2 .x2 .x8 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x4 24 false,
   .addSubShift .W64 .ADD .x3 .x3 .x6 .LSL 0,
   .logicalShift .W64 .ORR .x8 .xzr .x7 .LSL 0,
   .cbz .W64 false .x8 (28),
   .ldr .W32 .B8 false .x9 (.Offset .x3 0),
   .str .B8 .x9 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .addSubImm .W64 .SUB .x8 .x8 1 false,
   .b (-24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 16),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x2 104),
   .addSubShift .W64 .SUB .x3 .x3 .x7 .LSL 0,
   .addSubShift .W64 .ADD .x6 .x6 .x7 .LSL 0,
   .str .X64 .x7 (.Offset .x1 8),
   .str .X64 .x6 (.Offset .x4 16),
   .str .X64 .x3 (.Offset .x2 104),
   .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0,
   .bCond .EQ 12,
   .moveWide .W64 .MOVZ .x0 0 0,
   .b (28),
   .ldr .W64 .X64 false .x3 (.Offset .x4 0),
   .str .X64 .x3 (.Offset .x2 88),
   .addSubImm .W64 .ADDS .xzr .x3 1 false,
   .bCond .NE 8,
   .str .X64 .x3 (.Offset .x2 96),
   .bl (-41712),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32),
   .ret .lr]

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

end Libp2p.ChunkTake.ARM64
