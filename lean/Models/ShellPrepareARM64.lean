import Arm64.Trusted.ISA.Semantics
import Reference.ShellPrepare
import Proofs.Baseline

namespace Libp2p.ShellPrepare.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd,0x910003fd,0xd10043ff,0xa90007e0,0xaa0103e3,0x91002001,
   0x91004002,0x97ffffe9,0xa9400fe0,0xf9400069,0xb5000209,0x91006001,
   0x91008002,0x97ffffe3,0xa9400fe0,0xf9400069,0xb5000149,0x91008003,
   0xf9400000,0xd29fffe1,0xd2820442,0xd2800084,0x94000008,0x2a0003e0,
   0xf94007e9,0xf9000120,0xd2800000,0x910043ff,0xa8c17bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .addSubImm .W64 .SUB .sp .sp 16 false,
   .stp .W64 .x0 .x1 (.Offset .sp 0),
   .logicalShift .W64 .ORR (.gpr 3) .xzr .x1 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x0 8 false,
   .addSubImm .W64 .ADD (.gpr 2) .x0 16 false,
   .bl (-92),
   .ldp .W64 false .x0 (.gpr 3) (.Offset .sp 0),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 3) 0),
   .cbz .W64 true (.gpr 9) 64,
   .addSubImm .W64 .ADD .x1 .x0 24 false,
   .addSubImm .W64 .ADD (.gpr 2) .x0 32 false,
   .bl (-116),
   .ldp .W64 false .x0 (.gpr 3) (.Offset .sp 0),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 3) 0),
   .cbz .W64 true (.gpr 9) 40,
   .addSubImm .W64 .ADD (.gpr 3) .x0 32 false,
   .ldr .W64 .X64 false .x0 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x1 65535 0,
   .moveWide .W64 .MOVZ (.gpr 2) 4130 0,
   .moveWide .W64 .MOVZ (.gpr 4) 4 0,
   .bl 32,
   .logicalShift .W32 .ORR .x0 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8),
   .str .X64 .x0 (.Offset (.gpr 9) 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .sp .sp 16 false,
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

end Libp2p.ShellPrepare.ARM64
