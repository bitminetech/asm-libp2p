import Arm64.Trusted.ISA.Semantics
import Reference.StreamReset
import Models.HeapFreeARM64Contract

namespace Libp2p.StreamReset.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bd7bfd,0x910003fd,0xf9000be0,0xf940002c,0x8b0c000c,0xf90013ec,0xf9402d89,0xb100053f,0x54000140,0x8b09000a,0xf940014b,0xf9002d8b,0xf9000fe9,0x910063e1,0x97ffdd4e,0xf9400be0,0xf94013ec,0x17fffff5,0xf9003189,0xf900359f,0xf9400d89,0xd280040a,0xaa0a0129,0x9280100a,0x8a0a0129,0xf9000d89,0xd2800000,0xa8c37bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x12 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x12 .x0 .x12 .LSL 0,
   .str .X64 .x12 (.Offset .sp 32),
   .ldr .W64 .X64 false .x9 (.Offset .x12 88),
   .addSubImm .W64 .ADDS .xzr .x9 1 false,
   .bCond .EQ 40,
   .addSubShift .W64 .ADD .x10 .x0 .x9 .LSL 0,
   .ldr .W64 .X64 false .x11 (.Offset .x10 0),
   .str .X64 .x11 (.Offset .x12 88),
   .str .X64 .x9 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x1 .sp 24 false,
   .bl (-35528),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x12 (.Offset .sp 32),
   .b (-44),
   .str .X64 .x9 (.Offset .x12 96),
   .str .X64 .xzr (.Offset .x12 104),
   .ldr .W64 .X64 false .x9 (.Offset .x12 24),
   .moveWide .W64 .MOVZ .x10 32 0,
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .moveWide .W64 .MOVN .x10 128 0,
   .logicalShift .W64 .AND .x9 .x9 .x10 .LSL 0,
   .str .X64 .x9 (.Offset .x12 24),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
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

end Libp2p.StreamReset.ARM64
