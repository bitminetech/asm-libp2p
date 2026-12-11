import Arm64.Trusted.ISA.Semantics
import Reference.Params

namespace Libp2p.Params.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf942a003, 0xd2803904, 0x9b040c21, 0x8b010003, 0x91050021, 0xf9400064, 0xf100009f, 0x9a8103e1, 0xf9400464, 0xf27f009f, 0x9a8103e1, 0xf941cc04, 0xf100009f, 0x9a8103e1, 0xf9000041, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .ldr .W64 .X64 false x3 (.Offset .x0 1344),
   .moveWide .W64 .MOVZ x4 456 0,
   .dataProc3 .W64 .MADD .x1 .x1 x4 x3,
   .addSubShift .W64 .ADD x3 .x0 .x1 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x1 320 false,
   .ldr .W64 .X64 false x4 (.Offset x3 0),
   .addSubImm .W64 .SUBS .xzr x4 0 false,
   .condSelect .W64 .CSEL .x1 .xzr .x1 .EQ,
   .ldr .W64 .X64 false x4 (.Offset x3 8),
   .logicalImm .W64 .ANDS .xzr x4 2,
   .condSelect .W64 .CSEL .x1 .xzr .x1 .EQ,
   .ldr .W64 .X64 false x4 (.Offset .x0 920),
   .addSubImm .W64 .SUBS .xzr x4 0 false,
   .condSelect .W64 .CSEL .x1 .xzr .x1 .EQ,
   .str .X64 .x1 (.Offset x2 0),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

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

end Libp2p.Params.ARM64
