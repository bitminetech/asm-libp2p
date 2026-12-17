import Arm64.Trusted.ISA.Semantics
import Reference.ShellPollWindows
import Proofs.Baseline

namespace Libp2p.ShellPollWindows.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9400042,0xa9010fe2,0xf9400021,0x9400d6b3,
   0x36f80080,0xf9400be0,0x9400d737,0xd2800000,0x2a0003e0,0xf9400fe9,
   0xf9000120,0xd2800000,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0),
   .stp .W64 (.gpr 2) (.gpr 3) (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .bl 219852,
   .tbz .W32 false .x0 31 16,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .bl 220380,
   .moveWide .W64 .MOVZ .x0 0 0,
   .logicalShift .W32 .ORR .x0 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 24),
   .str .X64 .x0 (.Offset (.gpr 9) 0),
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

end Libp2p.ShellPollWindows.ARM64
