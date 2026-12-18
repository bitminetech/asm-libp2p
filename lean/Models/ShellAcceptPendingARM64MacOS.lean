import Arm64.Trusted.ISA.Semantics
import Reference.ShellAcceptPending
import Proofs.Baseline

namespace Libp2p.ShellAcceptPending.ARM64.MacOS
open Arm64

def words : List (BitVec 32) :=
  [0xa9b07bfd,0x910003fd,0xa90153f3,0xa9025bf5,0xa90363f7,0xaa0003f3,
   0xaa0103f4,0xf9400055,0xa9402a89,0xf9400a8b,0xcb0a0129,0xcb0b0129,
   0xf100e13f,0x54000623,0x8b0a0297,0x8b0b02f7,0x91022276,0xd2800218,
   0xf94002c9,0x91000529,0xb40000a9,0x910022d6,0xd1000718,0xb5ffff78,
   0x14000026,0xd2801009,0xf90063e9,0xf90067f5,0xd2800089,0xd280008a,
   0xa90d2be9,0xd2800049,0xd280002a,0xa90e2be9,0x910323e0,0x910103e1,
   0x910303e2,0x97fffa4b,0xf94067e0,0xf100001f,0x540002cb,0xaa0003f8,
   0xd28000c1,0xd2800022,0xf90067e2,0x910323e3,0xd2800084,0x94000015,
   0xa901feff,0xa902feff,0x910103e0,0x910303e1,0x910062e2,0x97fffaab,
   0xf90002d8,0xd2800709,0xd280002a,0xa9002ae9,0xf9000af8,0xf9400a8b,
   0x8b09016b,0xf9000a8b,0xd2800000,0xa94363f7,0xa9425bf5,0xa94153f3,
   0xa8d07bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-256)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 2) 0),
   .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0),
   .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 16),
   .addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 56 false,
   .bCond .CC (196),
   .addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 10) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 11) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 22) (.gpr 19) 136 false,
   .moveWide .W64 .MOVZ (.gpr 24) 16 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0),
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false,
   .cbz .W64 false (.gpr 9) (20),
   .addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 8 false,
   .addSubImm .W64 .SUB (.gpr 24) (.gpr 24) 1 false,
   .cbz .W64 true (.gpr 24) (-20),
   .b 152,
   .moveWide .W64 .MOVZ (.gpr 9) 128 0,
   .str .X64 (.gpr 9) (.Offset .sp 192),
   .str .X64 (.gpr 21) (.Offset .sp 200),
   .moveWide .W64 .MOVZ (.gpr 9) 4 0,
   .moveWide .W64 .MOVZ (.gpr 10) 4 0,
   .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 208),
   .moveWide .W64 .MOVZ (.gpr 9) 2 0,
   .moveWide .W64 .MOVZ (.gpr 10) 1 0,
   .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 224),
   .addSubImm .W64 .ADD .x0 .sp 200 false,
   .addSubImm .W64 .ADD .x1 .sp 64 false,
   .addSubImm .W64 .ADD (.gpr 2) .sp 192 false,
   .bl (-5844),
   .ldr .W64 .X64 false .x0 (.Offset .sp 200),
   .addSubImm .W64 .SUBS .xzr .x0 0 false,
   .bCond .LT (88),
   .logicalShift .W64 .ORR (.gpr 24) .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x1 6 0,
   .moveWide .W64 .MOVZ (.gpr 2) 1 0,
   .str .X64 (.gpr 2) (.Offset .sp 200),
   .addSubImm .W64 .ADD (.gpr 3) .sp 200 false,
   .moveWide .W64 .MOVZ (.gpr 4) 4 0,
   .bl 84,
   .stp .W64 .xzr .xzr (.Offset (.gpr 23) 24),
   .stp .W64 .xzr .xzr (.Offset (.gpr 23) 40),
   .addSubImm .W64 .ADD .x0 .sp 64 false,
   .addSubImm .W64 .ADD .x1 .sp 192 false,
   .addSubImm .W64 .ADD (.gpr 2) (.gpr 23) 24 false,
   .bl (-5460),
   .str .X64 (.gpr 24) (.Offset (.gpr 22) 0),
   .moveWide .W64 .MOVZ (.gpr 9) 56 0,
   .moveWide .W64 .MOVZ (.gpr 10) 1 0,
   .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 23) 0),
   .str .X64 (.gpr 24) (.Offset (.gpr 23) 16),
   .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 16),
   .addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 9) .LSL 0,
   .str .X64 (.gpr 11) (.Offset (.gpr 20) 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 256),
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

end Libp2p.ShellAcceptPending.ARM64.MacOS
