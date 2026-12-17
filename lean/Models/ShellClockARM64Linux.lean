import Arm64.Trusted.ISA.Semantics
import Reference.ShellClock
import Proofs.Baseline

namespace Libp2p.ShellClock.ARM64.Linux
open Arm64

def words : List (BitVec 32) :=
  [0xaa0003e6,0xd2800020,0x910020c1,0xd2800e28,0xd4000001,0xb50003a0,
   0xf94004c9,0xf94008ca,0xd288480b,0xf2a001eb,0x9b0b7d29,0xd2807d0b,
   0x9acb094a,0x8b0a0129,0xf90014c9,0x9acb0929,0xf90000c9,0xd2800000,
   0x910020c1,0xd2800e28,0xd4000001,0xb50001a0,0xf94004c9,0xf90018c9,
   0x910020c0,0xd2800401,0xd2800002,0xd28022c8,0xd4000001,0xd2800409,
   0xcb090000,0xb5000060,0xd2800000,0xd65f03c0,0xd2800100,0xd65f03c0]

def instructions : List Instr :=
  [.logicalShift .W64 .ORR (.gpr 6) .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x0 1 0,
   .addSubImm .W64 .ADD .x1 (.gpr 6) 8 false,
   .moveWide .W64 .MOVZ (.gpr 8) 113 0,
   .system false 0,
   .cbz .W64 true .x0 116,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 6) 8),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 6) 16),
   .moveWide .W64 .MOVZ (.gpr 11) 16960 0,
   .moveWide .W64 .MOVK (.gpr 11) 15 16,
   .dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 11) .xzr,
   .moveWide .W64 .MOVZ (.gpr 11) 1000 0,
   .dataProc2 .W64 .UDIV (.gpr 10) (.gpr 10) (.gpr 11),
   .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .str .X64 (.gpr 9) (.Offset (.gpr 6) 40),
   .dataProc2 .W64 .UDIV (.gpr 9) (.gpr 9) (.gpr 11),
   .str .X64 (.gpr 9) (.Offset (.gpr 6) 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .x1 (.gpr 6) 8 false,
   .moveWide .W64 .MOVZ (.gpr 8) 113 0,
   .system false 0,
   .cbz .W64 true .x0 52,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 6) 8),
   .str .X64 (.gpr 9) (.Offset (.gpr 6) 48),
   .addSubImm .W64 .ADD .x0 (.gpr 6) 8 false,
   .moveWide .W64 .MOVZ .x1 32 0,
   .moveWide .W64 .MOVZ (.gpr 2) 0 0,
   .moveWide .W64 .MOVZ (.gpr 8) 278 0,
   .system false 0,
   .moveWide .W64 .MOVZ (.gpr 9) 32 0,
   .addSubShift .W64 .SUB .x0 .x0 (.gpr 9) .LSL 0,
   .cbz .W64 true .x0 12,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 8 0,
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

end Libp2p.ShellClock.ARM64.Linux
