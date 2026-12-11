import Arm64.Trusted.ISA.Semantics
import Reference.GsReady

namespace Libp2p.GsReady.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xb9400402, 0x7100045f, 0x54000101, 0xf9402402, 0xf27f005f,
   0x540000a0, 0xf9402802, 0xb100045f, 0x9a9f07e2, 0x14000002,
   0xd2800002, 0xf9000022, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2

def instructions : List Instr :=
  [.ldr .W32 .W32 false x2 (.Offset .x0 4),
   .addSubImm .W32 .SUBS .xzr x2 1 false, .bCond .NE 32,
   .ldr .W64 .X64 false x2 (.Offset .x0 72),
   .logicalImm .W64 .ANDS .xzr x2 2, .bCond .EQ 20,
   .ldr .W64 .X64 false x2 (.Offset .x0 80),
   .addSubImm .W64 .ADDS .xzr x2 1 false,
   .condSelect .W64 .CSINC x2 .xzr .xzr .EQ, .b 8,
   .moveWide .W64 .MOVZ x2 0 0, .str .X64 x2 (.Offset .x1 0),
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

end Libp2p.GsReady.ARM64
