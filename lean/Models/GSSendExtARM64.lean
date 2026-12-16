import Arm64.Trusted.ISA.Semantics
import Reference.GSSendExt
import Models.HeapFreeARM64Contract

namespace Libp2p.GSSendExt.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9000be0,0xf9000fe1,0xf9426002,0xb40002c2,0xd2800082,0xf9000822,0xd2800062,0xf9000c22,0x94000762,0xf9400fe1,0xf9400422,0xb40001c2,0xf9400be0,0x8b020002,0xd2800643,0x39000043,0xd2800043,0x39000443,0xd2800a03,0x39000843,0xd2800023,0x39000c43,0xf9401423,0xf9000423,0x97ffd49e,0xd2800000,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x0 1216),
   .cbz .W64 false .x2 (88),
   .moveWide .W64 .MOVZ .x2 4 0,
   .str .X64 .x2 (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x2 3 0,
   .str .X64 .x2 (.Offset .x1 24),
   .bl (7560),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 8),
   .cbz .W64 false .x2 (56),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .moveWide .W64 .MOVZ .x3 50 0,
   .str .B8 .x3 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x3 2 0,
   .str .B8 .x3 (.Offset .x2 1),
   .moveWide .W64 .MOVZ .x3 80 0,
   .str .B8 .x3 (.Offset .x2 2),
   .moveWide .W64 .MOVZ .x3 1 0,
   .str .B8 .x3 (.Offset .x2 3),
   .ldr .W64 .X64 false .x3 (.Offset .x1 40),
   .str .X64 .x3 (.Offset .x1 8),
   .bl (-44424),
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.GSSendExt.ARM64
