import Arm64.Trusted.ISA.Semantics
import Models.PeerFind

namespace Libp2p.PeerFind.ARM64
open Arm64

abbrev Address := BitVec 64
abbrev inputLength : Reg := .gpr 2
abbrev output : Reg := .gpr 3
abbrev query : Reg := .gpr 19
abbrev queryLength : Reg := .gpr 20
abbrev cursor : Reg := .gpr 21
abbrev remaining : Reg := .gpr 22
abbrev savedOutput : Reg := .gpr 23
abbrev state : Reg := .gpr 24

def words : List (BitVec 32) :=
  [0xa9b67bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb,
   0xaa0003f8, 0xaa0103f3, 0xf9400054, 0xaa0303f7, 0xf9429b15, 0x8b150315, 0xf9429f16,
   0xb4000336, 0xb94006a9, 0x34000289,
   0x910062a0, 0xf9400aa1, 0xaa1303e2, 0xaa1403e3, 0xd2800605, 0xd2800604, 0xf90033e4,
   0xf90037ff, 0xa9077fe5, 0xa9080fe1, 0xf9004bff, 0xaa0003e1, 0x910183e0, 0x910243e3,
   0x97ffe1ad, 0xf9404be0, 0xb4000060, 0xcb1802a0, 0x14000005,
   0x9102e2b5, 0xd10006d6, 0x17ffffe8, 0xd2800000, 0xf90002e0, 0xd2800000,
   0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8ca7bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-160)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 query queryLength (.Offset .sp 16),
   .stp .W64 cursor remaining (.Offset .sp 32),
   .stp .W64 savedOutput state (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .logicalShift .W64 .ORR state .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR query .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false queryLength (.Offset inputLength 0),
   .logicalShift .W64 .ORR savedOutput .xzr output .LSL 0,
   .ldr .W64 .X64 false cursor (.Offset state 1328),
   .addSubShift .W64 .ADD cursor state cursor .LSL 0,
   .ldr .W64 .X64 false remaining (.Offset state 1336),
   .cbz .W64 false remaining 100,
   .ldr .W32 .W32 false .x9 (.Offset cursor 4),
   .cbz .W32 false .x9 80,
   .addSubImm .W64 .ADD .x0 cursor 24 false,
   .ldr .W64 .X64 false .x1 (.Offset cursor 16),
   .logicalShift .W64 .ORR inputLength .xzr query .LSL 0,
   .logicalShift .W64 .ORR output .xzr queryLength .LSL 0,
   .moveWide .W64 .MOVZ .x5 48 0, .moveWide .W64 .MOVZ .x4 48 0,
   .str .X64 .x4 (.Offset .sp 96), .str .X64 .xzr (.Offset .sp 104),
   .stp .W64 .x5 .xzr (.Offset .sp 112),
   .stp .W64 .x1 output (.Offset .sp 128),
   .str .X64 .xzr (.Offset .sp 144),
   .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 96 false,
   .addSubImm .W64 .ADD output .sp 144 false,
   .bl (-31052),
   .ldr .W64 .X64 false .x0 (.Offset .sp 144),
   .cbz .W64 false .x0 12,
   .addSubShift .W64 .SUB .x0 cursor state .LSL 0,
   .b 20,
   .addSubImm .W64 .ADD cursor cursor 184 false,
   .addSubImm .W64 .SUB remaining remaining 1 false,
   .b (-96),
   .moveWide .W64 .MOVZ .x0 0 0,
   .str .X64 .x0 (.Offset savedOutput 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false savedOutput state (.Offset .sp 48),
   .ldp .W64 false cursor remaining (.Offset .sp 32),
   .ldp .W64 false query queryLength (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 160),
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def site (base : Address) (index : Nat) : Address :=
  base + BitVec.ofNat 64 (4 * index)

def compareAt (base : Address) : Address := base - 30928

def resume (base : Address) : Address := site base 32

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Address) (memory : Memory) : Prop :=
  ∀ index : Fin words.length,
    (site base index).toNat % 4 = 0 ∧ memory.canExec (site base index) 4 = true ∧
    memory.read32 (site base index) = words[index.val]

theorem call_target (base : Address) : site base 31 + (-31052#64) = compareAt base := by
  change base + 124#64 + (-31052#64) = base - 30928#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch {base : Address} {memory : Memory} (loaded : HasImage base memory)
    (index : Fin words.length) :
    (program base).fetchMem memory (site base index) = some instructions[index.val]! := by
  obtain ⟨aligned, executable, word⟩ := loaded index
  have atSite := congrArg (fun list : List (Option Instr) => list[index.val]?) image_decode
  have wo : index.val < words.length := index.isLt
  have io : index.val < instructions.length := index.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem wo, List.getElem?_eq_getElem io,
    Option.map_some] at atSite
  have decoded : decode (words[index.val]'wo) = some instructions[index.val]! := by
    simpa only [getElem!_pos, io] using Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, word, Bool.not_true, decoded,
    ne_eq, not_true_eq_false]

end Libp2p.PeerFind.ARM64
