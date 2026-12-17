import Arm64.Trusted.ISA.Semantics
import Reference.ShellNonblock
import Proofs.Baseline

namespace Libp2p.ShellNonblock.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9400000,0xd2800029,0xf9000be9,0xd28ccfc1,0xf2b00081,
   0x910043e2,0x9400d727,0xd2800109,0x35000040,0xd2800009,0xaa0903e0,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x0 (.Offset .x0 0),
   .moveWide .W64 .MOVZ (.gpr 9) 1 0,
   .str .X64 (.gpr 9) (.Offset .sp 16),
   .moveWide .W64 .MOVZ .x1 0x667e 0,
   .moveWide .W64 .MOVK .x1 0x8004 16,
   .addSubImm .W64 .ADD (.gpr 2) .sp 16 false,
   .bl 220316,
   .moveWide .W64 .MOVZ (.gpr 9) 8 0,
   .cbz .W32 true .x0 8,
   .moveWide .W64 .MOVZ (.gpr 9) 0 0,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 9) .LSL 0,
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

end Libp2p.ShellNonblock.ARM64
