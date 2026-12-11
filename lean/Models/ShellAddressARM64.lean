import Arm64.Trusted.ISA.Semantics
import Reference.ShellAddress

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout familyPrefix)

def words (layout : Layout) : List (BitVec 32) :=
  let familyMove v6 := 0x5280000a ||| ((familyPrefix layout v6).setWidth 32 <<< (5 : Nat))
  [0xb9400029, 0x7100413f, 0x540001c0, 0x7100713f, 0x54000361,
   0x79400009, familyMove true, 0x6b0a013f, 0x540002e1,
   0xa940b00b, 0xb50001cb, 0x52bfffed, 0x6b0d019f, 0x54000161,
   0xd360fd8b, 0x14000006, 0x79400009, familyMove false, 0x6b0a013f, 0x54000181,
   0xb940040b, 0xd280000c, 0xd2800089, 0x14000002, 0xd28000c9,
   0x7940040a, 0x5ac0054a, 0xa9002849, 0xa901304b, 0xd2800000, 0xd65f03c0, 0xd2800040, 0xd65f03c0]

abbrev x9 : Reg := .gpr 9
abbrev x10 : Reg := .gpr 10
abbrev x11 : Reg := .gpr 11
abbrev x12 : Reg := .gpr 12
abbrev x13 : Reg := .gpr 13

def instructions (layout : Layout) : List Instr :=
  let compare left right := Instr.addSubShift .W32 .SUBS .xzr left right .LSL 0
  let familyMove v6 := Instr.moveWide .W32 .MOVZ x10 (familyPrefix layout v6) 0
  [.ldr .W32 .W32 false x9 (.Offset .x1 0),
   .addSubImm .W32 .SUBS .xzr x9 16 false, .bCond .EQ 56,
   .addSubImm .W32 .SUBS .xzr x9 28 false, .bCond .NE 108,
   .ldr .W32 .H16 false x9 (.Offset .x0 0), familyMove true, compare x9 x10, .bCond .NE 92,
   .ldp .W64 false x11 x12 (.Offset .x0 8), .cbz .W64 true x11 56,
   .moveWide .W32 .MOVZ x13 65535 16, compare x12 x13, .bCond .NE 44,
   .bitfield .W64 .UBFM x11 x12 32 63, .b 24,
   .ldr .W32 .H16 false x9 (.Offset .x0 0), familyMove false, compare x9 x10, .bCond .NE 48,
   .ldr .W32 .W32 false x11 (.Offset .x0 4),
   .moveWide .W64 .MOVZ x12 0 0, .moveWide .W64 .MOVZ x9 4 0, .b 8, .moveWide .W64 .MOVZ x9 6 0,
   .ldr .W32 .H16 false x10 (.Offset .x0 2), .dataProc1 .W32 .REV16 x10 x10,
   .stp .W64 x9 x10 (.Offset .x2 0), .stp .W64 x11 x12 (.Offset .x2 16),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr, .moveWide .W64 .MOVZ .x0 2 0, .ret .lr]

def path : PathKind → List Nat
  | .invalidExtent => List.range 5 ++ [31, 32]
  | .invalidIPv4 => [0, 1, 2] ++ List.range' 16 4 ++ [31, 32]
  | .invalidIPv6 => List.range 9 ++ [31, 32]
  | .ipv4 => [0, 1, 2] ++ List.range' 16 8 ++ List.range' 25 6
  | .ipv6Nonzero => List.range 11 ++ List.range' 24 7
  | .ipv6Other => List.range 14 ++ List.range' 24 7
  | .mapped => List.range 16 ++ List.range' 21 3 ++ List.range' 25 6

theorem decode_words (layout : Layout) : (words layout).map decode = (instructions layout).map some := by
  cases layout <;> decide +kernel

def program (layout : Layout) (base : BitVec 64) : Program :=
  Program.ofWords base (words layout) [] noSyscalls

def HasImage (layout : Layout) (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin 33,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words layout)[i.val]'(by exact i.isLt)

theorem fetch_instruction {layout : Layout} {base : BitVec 64} {memory : Memory}
    (loaded : HasImage layout base memory) (i : Fin 33) :
    (program layout base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some ((instructions layout)[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode ((words layout)[i.val]'(by exact i.isLt)) =
      some ((instructions layout)[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words layout)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by exact i.isLt),
      List.getElem?_eq_getElem (by exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.ShellAddress.ARM64
