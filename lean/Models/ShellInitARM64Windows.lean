import Arm64.Trusted.ISA.Semantics
import Reference.ShellInit
import Proofs.Baseline

namespace Libp2p.ShellInit.ARM64.Windows
open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd,0x910003fd,0xf9000be1,0x910083e1,0x97ffffc0,0xb5000480,
   0xd2800020,0xf9400be1,0xf9400022,0xf94013e3,0xeb03005f,0x540003c3,
   0x92800005,0x9100a026,0xd2800387,0xf90000c5,0x910020c6,0xd10004e7,
   0xb5ffffa7,0xf94017e7,0xf9401be2,0xf9401fe4,0xf94023e3,0xf94027e6,
   0xf9000427,0xf9000822,0xf9000c24,0xf900103f,0xf9002823,0xf9002c26,
   0xf900303f,0x8b060026,0xf90000c5,0xf90008df,0xf9000cdf,0x8b0400c6,
   0xd10004e7,0xb5ffff67,0xf900243f,0xaa0103e0,0x97fffe8c,0xa8c57bfd,
   0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x1 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 32 false,
   .bl (-256),
   .cbz .W64 true .x0 (144),
   .moveWide .W64 .MOVZ .x0 1 0,
   .ldr .W64 .X64 false .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false (.gpr 2) (.Offset .x1 0),
   .ldr .W64 .X64 false (.gpr 3) (.Offset .sp 32),
   .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0,
   .bCond .CC 120,
   .moveWide .W64 .MOVN (.gpr 5) 0 0,
   .addSubImm .W64 .ADD (.gpr 6) .x1 40 false,
   .moveWide .W64 .MOVZ (.gpr 7) 28 0,
   .str .X64 (.gpr 5) (.Offset (.gpr 6) 0),
   .addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 8 false,
   .addSubImm .W64 .SUB (.gpr 7) (.gpr 7) 1 false,
   .cbz .W64 true (.gpr 7) (-12),
   .ldr .W64 .X64 false (.gpr 7) (.Offset .sp 40),
   .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 48),
   .ldr .W64 .X64 false (.gpr 4) (.Offset .sp 56),
   .ldr .W64 .X64 false (.gpr 3) (.Offset .sp 64),
   .ldr .W64 .X64 false (.gpr 6) (.Offset .sp 72),
   .str .X64 (.gpr 7) (.Offset .x1 8),
   .str .X64 (.gpr 2) (.Offset .x1 16),
   .str .X64 (.gpr 4) (.Offset .x1 24),
   .str .X64 .xzr (.Offset .x1 32),
   .str .X64 (.gpr 3) (.Offset .x1 80),
   .str .X64 (.gpr 6) (.Offset .x1 88),
   .str .X64 .xzr (.Offset .x1 96),
   .addSubShift .W64 .ADD (.gpr 6) .x1 (.gpr 6) .LSL 0,
   .str .X64 (.gpr 5) (.Offset (.gpr 6) 0),
   .str .X64 .xzr (.Offset (.gpr 6) 16),
   .str .X64 .xzr (.Offset (.gpr 6) 24),
   .addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 4) .LSL 0,
   .addSubImm .W64 .SUB (.gpr 7) (.gpr 7) 1 false,
   .cbz .W64 true (.gpr 7) (-20),
   .str .X64 .xzr (.Offset .x1 72),
   .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0,
   .bl (-1488),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 80),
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

end Libp2p.ShellInit.ARM64.Windows
