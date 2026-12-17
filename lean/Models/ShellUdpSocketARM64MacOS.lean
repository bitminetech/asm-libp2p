import Arm64.Trusted.ISA.Semantics
import Reference.ShellUdpSocket
import Proofs.Baseline

namespace Libp2p.ShellUdpSocket.ARM64.MacOS
open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9000be0,0xf9400000,0xd2800041,0xd2800002,
   0x94000018,0x93407c00,0xf9400be9,0xf9000120,0x9100040a,0xb40000ea,
   0xaa0903e0,0x9100a121,0x97ffff7e,0xf9400be9,0xf940152a,0xb400014a,
   0x9400000d,0xb940000a,0xf9400be9,0xf9400120,0xcb0a03ea,0xf900012a,
   0x9100040a,0xb400004a,0x94000006,0xd2800000,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x0 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x1 2 0,
   .moveWide .W64 .MOVZ (.gpr 2) 0 0,
   .bl 96,
   .bitfield .W64 .SBFM .x0 .x0 0 31,
   .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16),
   .str .X64 .x0 (.Offset (.gpr 9) 0),
   .addSubImm .W64 .ADD (.gpr 10) .x0 1 false,
   .cbz .W64 false (.gpr 10) 28,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 9) .LSL 0,
   .addSubImm .W64 .ADD .x1 (.gpr 9) 40 false,
   .bl (-520),
   .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 40),
   .cbz .W64 false (.gpr 10) 40,
   .bl 52,
   .ldr .W32 .W32 false (.gpr 10) (.Offset .x0 0),
   .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16),
   .ldr .W64 .X64 false .x0 (.Offset (.gpr 9) 0),
   .addSubShift .W64 .SUB (.gpr 10) .xzr (.gpr 10) .LSL 0,
   .str .X64 (.gpr 10) (.Offset (.gpr 9) 0),
   .addSubImm .W64 .ADD (.gpr 10) .x0 1 false,
   .cbz .W64 false (.gpr 10) 8,
   .bl 24,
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

end Libp2p.ShellUdpSocket.ARM64.MacOS
