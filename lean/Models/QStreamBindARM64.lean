import Arm64.Trusted.ISA.Semantics
import Reference.QStreamBind

namespace Libp2p.QStreamBind.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400022, 0xf9400423, 0x8b030004, 0xf9000882, 0x2a0203e2,
   0xf9429404, 0xeb04005f, 0x54000142, 0xf9429004, 0xcb040063,
   0xd344fc63, 0x5286f4e4, 0x72bd37a4, 0x1b047c63, 0xf942e804,
   0x8b040004, 0xb8227883, 0xd2800000, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4

def instructions : List Instr :=
  [.ldr .W64 .X64 false x2 (.Offset x1 0),
   .ldr .W64 .X64 false x3 (.Offset x1 8),
   .addSubShift .W64 .ADD x4 .x0 x3 .LSL 0,
   .str .X64 x2 (.Offset x4 16),
   .logicalShift .W32 .ORR x2 .xzr x2 .LSL 0,
   .ldr .W64 .X64 false x4 (.Offset .x0 1320),
   .addSubShift .W64 .SUBS .xzr x2 x4 .LSL 0,
   .bCond .CS 40,
   .ldr .W64 .X64 false x4 (.Offset .x0 1312),
   .addSubShift .W64 .SUB x3 x3 x4 .LSL 0,
   .bitfield .W64 .UBFM x3 x3 4 63,
   .moveWide .W32 .MOVZ x4 0x37a7 0,
   .moveWide .W32 .MOVK x4 0xe9bd 16,
   .dataProc3 .W32 .MADD x3 x3 x4 .xzr,
   .ldr .W64 .X64 false x4 (.Offset .x0 1488),
   .addSubShift .W64 .ADD x4 .x0 x4 .LSL 0,
   .str .W32 x3 (.RegOffset x4 x2 .UXTX 2),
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

end Libp2p.QStreamBind.ARM64
