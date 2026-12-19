import Models.MplexHeaderRISCV64
import UpstreamSHA.Models.RISCV64SHA256Image
import Reference.Shuffle

namespace Libp2p.Shuffle.RISCV64

open LeanRV64D
open VarintLength.RISCV64 (Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

private abbrev r : BitVec 5 → regidx := .Regidx

abbrev Relocation := BitVec 20

def draw (base : Word) (imm : Relocation) := base + 36 + (jumpOffset imm).signExtend 64

def linux : Relocation := 1024846

def sites (imm : Relocation) : List Site :=
  [⟨0, .compressed 0x7179, .C_ADDI16SP (-3), .ITYPE (-48, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xf406, .C_SDSP (5, r 1), .STORE (40, r 1, r 2, 8)⟩,
   ⟨4, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8), .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨8, .base 0x0085b303, .LOAD (8, r 11, r 6, false, 8), .LOAD (8, r 11, r 6, false, 8)⟩,
   ⟨12, .compressed 0x028a, .C_SLLI (2, r 5), .SHIFTIOP (2, r 5, r 5, .SLLI)⟩,
   ⟨14, .compressed 0x92aa, .C_ADD (r 5, r 10), .RTYPE (r 10, r 5, r 5, .ADD)⟩,
   ⟨16, .compressed 0xe432, .C_SDSP (1, r 12), .STORE (8, r 12, r 2, 8)⟩,
   ⟨18, .compressed 0xe816, .C_SDSP (2, r 5), .STORE (16, r 5, r 2, 8)⟩,
   ⟨20, .compressed 0x4385, .C_LI (1, r 7), .ITYPE (1, r 0, r 7, .ADDI)⟩,
   ⟨22, .base 0x0263fa63, .BTYPE (52, r 6, r 7, .BGEU), .BTYPE (52, r 6, r 7, .BGEU)⟩,
   ⟨26, .compressed 0xe01a, .C_SDSP (0, r 6), .STORE (0, r 6, r 2, 8)⟩,
   ⟨28, .compressed 0x137d, .C_ADDI (-1, r 6), .ITYPE (-1, r 6, r 6, .ADDI)⟩,
   ⟨30, .compressed 0xec1a, .C_SDSP (3, r 6), .STORE (24, r 6, r 2, 8)⟩,
   ⟨32, .compressed 0x6522, .C_LDSP (1, r 10), .LOAD (8, r 2, r 10, false, 8)⟩,
   ⟨34, .compressed 0x858a, .C_MV (r 11, r 2), .RTYPE (r 2, r 0, r 11, .ADD)⟩,
   ⟨36, .base (jumpWord imm), .JAL (jumpOffset imm, r 1), .JAL (jumpOffset imm, r 1)⟩,
   ⟨40, .compressed 0x6282, .C_LDSP (0, r 5), .LOAD (0, r 2, r 5, false, 8)⟩,
   ⟨42, .compressed 0x63c2, .C_LDSP (2, r 7), .LOAD (16, r 2, r 7, false, 8)⟩,
   ⟨44, .compressed 0x6362, .C_LDSP (3, r 6), .LOAD (24, r 2, r 6, false, 8)⟩,
   ⟨46, .compressed 0x028a, .C_SLLI (2, r 5), .SHIFTIOP (2, r 5, r 5, .SLLI)⟩,
   ⟨48, .compressed 0x929e, .C_ADD (r 5, r 7), .RTYPE (r 7, r 5, r 5, .ADD)⟩,
   ⟨50, .base 0x00231e13, .SHIFTIOP (2, r 6, r 28, .SLLI), .SHIFTIOP (2, r 6, r 28, .SLLI)⟩,
   ⟨54, .compressed 0x9e1e, .C_ADD (r 28, r 7), .RTYPE (r 7, r 28, r 28, .ADD)⟩,
   ⟨56, .base 0x0002ae83, .LOAD (0, r 5, r 29, false, 4), .LOAD (0, r 5, r 29, false, 4)⟩,
   ⟨60, .base 0x000e2f03, .LOAD (0, r 28, r 30, false, 4), .LOAD (0, r 28, r 30, false, 4)⟩,
   ⟨64, .base 0x01e2a023, .STORE (0, r 30, r 5, 4), .STORE (0, r 30, r 5, 4)⟩,
   ⟨68, .base 0x01de2023, .STORE (0, r 29, r 28, 4), .STORE (0, r 29, r 28, 4)⟩,
   ⟨72, .compressed 0xb7f1, .C_J (-26), .JAL (-52, r 0)⟩,
   ⟨74, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨76, .compressed 0x70a2, .C_LDSP (5, r 1), .LOAD (40, r 2, r 1, false, 8)⟩,
   ⟨78, .compressed 0x6145, .C_ADDI16SP 3, .ITYPE (48, r 2, r 2, .ADDI)⟩,
   ⟨80, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image (imm : Relocation) : List UInt8 :=
  ((sites imm).flatMap (fun site => site.encoding.bytes)).map UInt8.ofBitVec

end Libp2p.Shuffle.RISCV64
