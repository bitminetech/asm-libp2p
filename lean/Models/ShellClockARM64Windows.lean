import Arm64.Trusted.ISA.Semantics
import Reference.ShellClock
import Proofs.Baseline

namespace Libp2p.ShellClock.ARM64.Windows
open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9000be0,0x91002000,0x9400d0d5,0x34000520,
   0xf9400be6,0x910040c0,0x9400d0d4,0x340004a0,0xf9400be6,0xf94004c9,
   0xf94008ca,0x9aca092b,0x9b0aa56c,0xd288480d,0xf2a001ed,0x9b0d7d6b,
   0x9b0d7d8c,0x9aca098c,0x8b0c016b,0xf90014cb,0xd2807d0d,0x9acd096b,
   0xf90000cb,0x910020c0,0x9400d0bc,0xf9400be6,0xf94004c9,0xd290000a,
   0xf2baa7ca,0xf2d63bca,0xf2e033aa,0xcb0a0129,0xd292d00a,0xf2a0130a,
   0x9aca0929,0xf90018c9,0xd2800000,0x910020c1,0x52800402,0x52800043,
   0x9400d05e,0x35000060,0xd2800000,0x14000002,0xd2800100,0xa8c27bfd,
   0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x0 .x0 8 false,
   .bl 213844,
   .cbz .W32 false .x0 164,
   .ldr .W64 .X64 false (.gpr 6) (.Offset .sp 16),
   .addSubImm .W64 .ADD .x0 (.gpr 6) 16 false,
   .bl 213840,
   .cbz .W32 false .x0 148,
   .ldr .W64 .X64 false (.gpr 6) (.Offset .sp 16),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 6) 8),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 6) 16),
   .dataProc2 .W64 .UDIV (.gpr 11) (.gpr 9) (.gpr 10),
   .dataProc3 .W64 .MSUB (.gpr 12) (.gpr 11) (.gpr 10) (.gpr 9),
   .moveWide .W64 .MOVZ (.gpr 13) 16960 0,
   .moveWide .W64 .MOVK (.gpr 13) 15 16,
   .dataProc3 .W64 .MADD (.gpr 11) (.gpr 11) (.gpr 13) .xzr,
   .dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 13) .xzr,
   .dataProc2 .W64 .UDIV (.gpr 12) (.gpr 12) (.gpr 10),
   .addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 12) .LSL 0,
   .str .X64 (.gpr 11) (.Offset (.gpr 6) 40),
   .moveWide .W64 .MOVZ (.gpr 13) 1000 0,
   .dataProc2 .W64 .UDIV (.gpr 11) (.gpr 11) (.gpr 13),
   .str .X64 (.gpr 11) (.Offset (.gpr 6) 0),
   .addSubImm .W64 .ADD .x0 (.gpr 6) 8 false,
   .bl 213744,
   .ldr .W64 .X64 false (.gpr 6) (.Offset .sp 16),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 6) 8),
   .moveWide .W64 .MOVZ (.gpr 10) 32768 0,
   .moveWide .W64 .MOVK (.gpr 10) 54590 16,
   .moveWide .W64 .MOVK (.gpr 10) 45534 32,
   .moveWide .W64 .MOVK (.gpr 10) 413 48,
   .addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 10) 38528 0,
   .moveWide .W64 .MOVK (.gpr 10) 152 16,
   .dataProc2 .W64 .UDIV (.gpr 9) (.gpr 9) (.gpr 10),
   .str .X64 (.gpr 9) (.Offset (.gpr 6) 48),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .x1 (.gpr 6) 8 false,
   .moveWide .W32 .MOVZ (.gpr 2) 32 0,
   .moveWide .W32 .MOVZ (.gpr 3) 2 0,
   .bl 213368,
   .cbz .W32 true .x0 12,
   .moveWide .W64 .MOVZ .x0 0 0,
   .b 8,
   .moveWide .W64 .MOVZ .x0 8 0,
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

end Libp2p.ShellClock.ARM64.Windows
