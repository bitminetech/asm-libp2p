import Arm64.Trusted.ISA.Semantics
import Reference.CheckAddr

namespace Libp2p.CheckAddr.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400001, 0xf9400402, 0x927ef821, 0xd27e0021, 0xd350fc42,
   0xaa020021, 0xf100003f, 0x9a9f07e0, 0xd37ff800, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2

def instructions : List Instr :=
  [.ldr .W64 .X64 false x1 (.Offset .x0 0),
   .ldr .W64 .X64 false x2 (.Offset .x0 8),
   .logicalImm .W64 .AND x1 x1 0xfffffffffffffffd,
   .logicalImm .W64 .EOR x1 x1 4,
   .bitfield .W64 .UBFM x2 x2 16 63,
   .logicalShift .W64 .ORR x1 x1 x2 .LSL 0,
   .addSubImm .W64 .SUBS .xzr x1 0 false,
   .condSelect .W64 .CSINC .x0 .xzr .xzr .EQ,
   .bitfield .W64 .UBFM .x0 .x0 63 62,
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

end Libp2p.CheckAddr.ARM64
