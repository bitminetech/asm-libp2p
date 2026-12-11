import Arm64.Trusted.ISA.Semantics
import Reference.ShellSockaddr

namespace Libp2p.ShellSockaddr.ARM64

open Arm64

def words (layout : Layout) : List (BitVec 32) :=
  let familyMove v6 := 0x5280000b ||| ((familyPrefix layout v6).setWidth 32 <<< (5 : Nat))
  [0xf9400009, 0xf940040a, 0x5ac0054a, 0xa9007c3f, 0xa9017c3f, 0xf100193f, 0x54000140,
   familyMove false, 0x7900002b, 0x7900042a, 0xb940100b, 0xb900042b, 0xd280020b,
   0xf900004b, 0xd2800000, 0xd65f03c0, familyMove true, 0x7900002b, 0x7900042a,
   0xa941300b, 0xa900b02b, 0xd280038b, 0xf900004b, 0xd2800000, 0xd65f03c0]

abbrev x9 : Reg := .gpr 9
abbrev x10 : Reg := .gpr 10
abbrev x11 : Reg := .gpr 11
abbrev x12 : Reg := .gpr 12

def instructions (layout : Layout) : List Instr :=
  let familyMove v6 := Instr.moveWide .W32 .MOVZ x11 (familyPrefix layout v6) 0
  [.ldr .W64 .X64 false x9 (.Offset .x0 0),
   .ldr .W64 .X64 false x10 (.Offset .x0 8),
   .dataProc1 .W32 .REV16 x10 x10,
   .stp .W64 .xzr .xzr (.Offset .x1 0),
   .stp .W64 .xzr .xzr (.Offset .x1 16),
   .addSubImm .W64 .SUBS .xzr x9 6 false,
   .bCond .EQ 40,
   familyMove false, .str .H16 x11 (.Offset .x1 0), .str .H16 x10 (.Offset .x1 2),
   .ldr .W32 .W32 false x11 (.Offset .x0 16), .str .W32 x11 (.Offset .x1 4),
   .moveWide .W64 .MOVZ x11 16 0, .str .X64 x11 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr,
   familyMove true, .str .H16 x11 (.Offset .x1 0), .str .H16 x10 (.Offset .x1 2),
   .ldp .W64 false x11 x12 (.Offset .x0 16), .stp .W64 x11 x12 (.Offset .x1 8),
   .moveWide .W64 .MOVZ x11 28 0, .str .X64 x11 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def path (v6 : Bool) : List Nat :=
  List.range 7 ++ if v6 then List.range' 16 9 else List.range' 7 9

theorem decode_words (layout : Layout) : (words layout).map decode = (instructions layout).map some := by
  cases layout <;> decide +kernel

def program (layout : Layout) (base : BitVec 64) : Program :=
  Program.ofWords base (words layout) [] noSyscalls

def HasImage (layout : Layout) (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin (words layout).length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words layout)[i.val]

theorem fetch_instruction {layout : Layout} {base : BitVec 64} {memory : Memory}
    (loaded : HasImage layout base memory) (i : Fin (words layout).length) :
    (program layout base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some ((instructions layout)[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words layout)[i.val] = some ((instructions layout)[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words layout)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions layout).length by exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.ShellSockaddr.ARM64
