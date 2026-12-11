import Arm64.Trusted.ISA.Semantics
import Reference.StreamIndex

namespace Libp2p.StreamIndex.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf9429000, 0xcb000020, 0xd28de9c3, 0xf2ba6f43, 0xf2c00023,
   0x9b037c00, 0xd3459000, 0xf9000040, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .ldr .W64 .X64 false .x0 (.Offset .x0 1312),
   .addSubShift .W64 .SUB .x0 .x1 .x0 .LSL 0,
   .moveWide .W64 .MOVZ x3 0x6f4e 0,
   .moveWide .W64 .MOVK x3 0xd37a 16,
   .moveWide .W64 .MOVK x3 1 32,
   .dataProc3 .W64 .MADD .x0 .x0 x3 .xzr,
   .bitfield .W64 .UBFM .x0 .x0 5 36,
   .str .X64 .x0 (.Offset x2 0),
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

end Libp2p.StreamIndex.ARM64
