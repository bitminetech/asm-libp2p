import Arm64.Trusted.ISA.Semantics
import Reference.ShellUdpRead
import Proofs.Baseline

namespace Libp2p.ShellUdpRead.ARM64.Linux
open Arm64

def words : List (BitVec 32) :=
  [0xa9b37bfd,0x910003fd,0xa90153f3,0xa9025bf5,0xa90363f7,0xaa0003f3,
   0xaa0103f4,0xf9400055,0x9101a269,0xf8757936,0xa9402a89,0xf9400a8b,
   0xcb0a0129,0xcb0b0129,0xf121013f,0x540003e3,0x8b0a0297,0x8b0b02f7,
   0xd2801009,0xf90063e9,0xaa1603e0,0x910102e1,0xd2810002,0x910103e4,
   0x910303e5,0xd2800803,0xd28019e8,0xd4000001,0xf120001f,0x54000228,
   0xaa0003f8,0x910103e0,0x910303e1,0x910062e2,0x97fffd96,0xb5000160,
   0x91011f0a,0x927df14a,0xd280030b,0xa9002eea,0xf9000af5,0xf9001ef8,
   0xf9400a8b,0x8b0a016b,0xf9000a8b,0x17ffffdd,0xd2800000,0xa94363f7,
   0xa9425bf5,0xa94153f3,0xa8cd7bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-208)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 2) 0),
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 19) 104 false,
   .ldr .W64 .X64 false (.gpr 22) (.RegOffset (.gpr 9) (.gpr 21) .UXTX 3),
   .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0),
   .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 16),
   .addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false,
   .bCond .CC (124),
   .addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 10) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 11) .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 9) 128 0,
   .str .X64 (.gpr 9) (.Offset .sp 192),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0,
   .addSubImm .W64 .ADD .x1 (.gpr 23) 64 false,
   .moveWide .W64 .MOVZ (.gpr 2) 2048 0,
   .addSubImm .W64 .ADD (.gpr 4) .sp 64 false,
   .addSubImm .W64 .ADD (.gpr 5) .sp 192 false,
   .moveWide .W64 .MOVZ (.gpr 3) 64 0,
   .moveWide .W64 .MOVZ (.gpr 8) 207 0,
   .system false 0,
   .addSubImm .W64 .SUBS .xzr .x0 2048 false,
   .bCond .HI (68),
   .logicalShift .W64 .ORR (.gpr 24) .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 64 false,
   .addSubImm .W64 .ADD .x1 .sp 192 false,
   .addSubImm .W64 .ADD (.gpr 2) (.gpr 23) 24 false,
   .bl (-2472),
   .cbz .W64 true .x0 (44),
   .addSubImm .W64 .ADD (.gpr 10) (.gpr 24) 71 false,
   .logicalImm .W64 .AND (.gpr 10) (.gpr 10) 0xfffffffffffffff8,
   .moveWide .W64 .MOVZ (.gpr 11) 24 0,
   .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 23) 0),
   .str .X64 (.gpr 21) (.Offset (.gpr 23) 16),
   .str .X64 (.gpr 24) (.Offset (.gpr 23) 56),
   .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 16),
   .addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 10) .LSL 0,
   .str .X64 (.gpr 11) (.Offset (.gpr 20) 16),
   .b (-140),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 208),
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

end Libp2p.ShellUdpRead.ARM64.Linux
