import Arm64.Trusted.ISA.Semantics
import Models.BackoffSecs

namespace Libp2p.BackoffSecs.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400003, 0xd343fc62, 0xd29ef9e4, 0xf2bc6a64, 0xf2d374a4,
   0xf2e41884, 0x9bc47c42, 0xd344fc42, 0xd2807d04, 0x9b047c44,
   0xeb03009f, 0x9a820442, 0xf9000022, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4

def instructions : List Instr :=
  [.ldr .W64 .X64 false x3 (.Offset .x0 0),
   .bitfield .W64 .UBFM x2 x3 3 63,
   .moveWide .W64 .MOVZ x4 0xf7cf 0,
   .moveWide .W64 .MOVK x4 0xe353 16,
   .moveWide .W64 .MOVK x4 0x9ba5 32,
   .moveWide .W64 .MOVK x4 0x20c4 48,
   .dataProc3 .W64 .UMULH x2 x2 x4 .xzr,
   .bitfield .W64 .UBFM x2 x2 4 63,
   .moveWide .W64 .MOVZ x4 1000 0,
   .dataProc3 .W64 .MADD x4 x2 x4 .xzr,
   .addSubShift .W64 .SUBS .xzr x4 x3 .LSL 0,
   .condSelect .W64 .CSINC x2 x2 x2 .EQ,
   .str .X64 x2 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.BackoffSecs.ARM64
