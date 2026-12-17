import Arm64.Trusted.ISA.Semantics
import Reference.ShellClock
import Proofs.Baseline

namespace Libp2p.ShellClock.ARM64.MacOS
open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9000be0,0xd28000c0,0x94000019,0xb40002a0,
   0xf9400be6,0xd2807d09,0x9ac90800,0xf90014c0,0x9ac90800,0xf90000c0,
   0xd2800000,0x94000010,0xb4000180,0xf9400be6,0xd2994009,0xf2a77349,
   0x9ac90800,0xf90018c0,0x910020c0,0xd2800401,0x94000008,0x35000060,
   0xd2800000,0x14000002,0xd2800100,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .moveWide .W64 .MOVZ .x0 6 0,
   .bl 100,
   .cbz .W64 false .x0 84,
   .ldr .W64 .X64 false (.gpr 6) (.Offset .sp 16),
   .moveWide .W64 .MOVZ (.gpr 9) 1000 0,
   .dataProc2 .W64 .UDIV .x0 .x0 (.gpr 9),
   .str .X64 .x0 (.Offset (.gpr 6) 40),
   .dataProc2 .W64 .UDIV .x0 .x0 (.gpr 9),
   .str .X64 .x0 (.Offset (.gpr 6) 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .bl 64,
   .cbz .W64 false .x0 48,
   .ldr .W64 .X64 false (.gpr 6) (.Offset .sp 16),
   .moveWide .W64 .MOVZ (.gpr 9) 51712 0,
   .moveWide .W64 .MOVK (.gpr 9) 15258 16,
   .dataProc2 .W64 .UDIV .x0 .x0 (.gpr 9),
   .str .X64 .x0 (.Offset (.gpr 6) 48),
   .addSubImm .W64 .ADD .x0 (.gpr 6) 8 false,
   .moveWide .W64 .MOVZ .x1 32 0,
   .bl 32,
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

end Libp2p.ShellClock.ARM64.MacOS
