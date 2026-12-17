import Arm64.Trusted.ISA.Semantics
import Reference.ShellDrop
import Proofs.Baseline

namespace Libp2p.ShellDrop.ARM64.Windows
open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd,0x910003fd,0xf9400023,0xf9400424,0xf9400825,0xd2800406,
   0x8b050084,0xcb040063,0xeb06007f,0x54000283,0xf9400407,0xf9400042,
   0xf9400008,0x8b040024,0x8b0600a5,0xf9000825,0xf9000086,0xd28000c6,
   0xf9000486,0xf9000887,0xf9000c82,0x92800006,0xf9000006,0xf900081f,
   0xf9000c1f,0xaa0803e0,0x9400d558,0xd2800000,0x14000002,0xd2800020,
   0xa8c17bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false (.gpr 3) (.Offset .x1 0),
   .ldr .W64 .X64 false (.gpr 4) (.Offset .x1 8),
   .ldr .W64 .X64 false (.gpr 5) (.Offset .x1 16),
   .moveWide .W64 .MOVZ (.gpr 6) 32 0,
   .addSubShift .W64 .ADD (.gpr 4) (.gpr 4) (.gpr 5) .LSL 0,
   .addSubShift .W64 .SUB (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 6) .LSL 0,
   .bCond .CC 80,
   .ldr .W64 .X64 false (.gpr 7) (.Offset .x0 8),
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0),
   .ldr .W64 .X64 false (.gpr 8) (.Offset .x0 0),
   .addSubShift .W64 .ADD (.gpr 4) .x1 (.gpr 4) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 5) (.gpr 5) (.gpr 6) .LSL 0,
   .str .X64 (.gpr 5) (.Offset .x1 16),
   .str .X64 (.gpr 6) (.Offset (.gpr 4) 0),
   .moveWide .W64 .MOVZ (.gpr 6) 6 0,
   .str .X64 (.gpr 6) (.Offset (.gpr 4) 8),
   .str .X64 (.gpr 7) (.Offset (.gpr 4) 16),
   .str .X64 (.gpr 2) (.Offset (.gpr 4) 24),
   .moveWide .W64 .MOVN (.gpr 6) 0 0,
   .str .X64 (.gpr 6) (.Offset .x0 0),
   .str .X64 .xzr (.Offset .x0 16),
   .str .X64 .xzr (.Offset .x0 24),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 8) .LSL 0,
   .bl 218464,
   .moveWide .W64 .MOVZ .x0 0 0,
   .b 8,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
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

end Libp2p.ShellDrop.ARM64.Windows
