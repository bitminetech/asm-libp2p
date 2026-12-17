import Arm64.Trusted.ISA.Semantics
import Reference.ShellClose
import Proofs.Baseline

namespace Libp2p.ShellClose.ARM64.Linux
open Arm64

def words : List (BitVec 32) :=
  [0xa9bd7bfd,0x910003fd,0xf9000be0,0xf900101f,0xf900301f,0x9100a006,
   0xd2800307,0xd2800004,0xf94000c0,0x92800005,0xf90000c5,0xb50000c4,
   0x910020c6,0xd10054e5,0xb50000a5,0x910080c6,0x14000003,0xf90008df,
   0x8b0400c6,0x91000405,0xb4000125,0xf9000fe6,0xf90013e7,0xf90017e4,
   0xd2800728,0xd4000001,0xf9400fe6,0xf94013e7,0xf94017e4,0xd10004e7,
   0xb5fffd47,0xf9400be0,0xb50000c4,0xf9402c06,0x8b060006,0xf9400407,
   0xf9400c04,0x17ffffe3,0xd2800000,0xa8c37bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .xzr (.Offset .x0 32),
   .str .X64 .xzr (.Offset .x0 96),
   .addSubImm .W64 .ADD (.gpr 6) .x0 40 false,
   .moveWide .W64 .MOVZ (.gpr 7) 24 0,
   .moveWide .W64 .MOVZ (.gpr 4) 0 0,
   .ldr .W64 .X64 false .x0 (.Offset (.gpr 6) 0),
   .moveWide .W64 .MOVN (.gpr 5) 0 0,
   .str .X64 (.gpr 5) (.Offset (.gpr 6) 0),
   .cbz .W64 true (.gpr 4) (24),
   .addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 8 false,
   .addSubImm .W64 .SUB (.gpr 5) (.gpr 7) 21 false,
   .cbz .W64 true (.gpr 5) (20),
   .addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 32 false,
   .b 12,
   .str .X64 .xzr (.Offset (.gpr 6) 16),
   .addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 4) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 5) .x0 1 false,
   .cbz .W64 false (.gpr 5) (36),
   .str .X64 (.gpr 6) (.Offset .sp 24),
   .str .X64 (.gpr 7) (.Offset .sp 32),
   .str .X64 (.gpr 4) (.Offset .sp 40),
   .moveWide .W64 .MOVZ (.gpr 8) 57 0,
   .system false 0,
   .ldr .W64 .X64 false (.gpr 6) (.Offset .sp 24),
   .ldr .W64 .X64 false (.gpr 7) (.Offset .sp 32),
   .ldr .W64 .X64 false (.gpr 4) (.Offset .sp 40),
   .addSubImm .W64 .SUB (.gpr 7) (.gpr 7) 1 false,
   .cbz .W64 true (.gpr 7) (-88),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .cbz .W64 true (.gpr 4) (24),
   .ldr .W64 .X64 false (.gpr 6) (.Offset .x0 88),
   .addSubShift .W64 .ADD (.gpr 6) .x0 (.gpr 6) .LSL 0,
   .ldr .W64 .X64 false (.gpr 7) (.Offset .x0 8),
   .ldr .W64 .X64 false (.gpr 4) (.Offset .x0 24),
   .b (-116),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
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

end Libp2p.ShellClose.ARM64.Linux
