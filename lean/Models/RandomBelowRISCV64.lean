import Models.MplexHeaderRISCV64
import UpstreamSHA.Models.RISCV64SHA256Image
import Reference.RandomBelow

namespace Libp2p.RandomBelow.RISCV64

open LeanRV64D
open VarintLength.RISCV64 (Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

private abbrev r : BitVec 5 → regidx := .Regidx

abbrev Relocation := BitVec 20

def draw (base : Word) (imm : Relocation) := base + 8 + (jumpOffset imm).signExtend 64

def linux : Relocation := 1048428

def sites (imm : Relocation) : List Site :=
  [⟨0, .compressed 0x7179, .C_ADDI16SP (-3), .ITYPE (-48, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xf406, .C_SDSP (5, r 1), .STORE (40, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xf02e, .C_SDSP (4, r 11), .STORE (32, r 11, r 2, 8)⟩,
   ⟨6, .compressed 0x858a, .C_MV (r 11, r 2), .RTYPE (r 2, r 0, r 11, .ADD)⟩,
   ⟨8, .base (jumpWord imm), .JAL (jumpOffset imm, r 1), .JAL (jumpOffset imm, r 1)⟩,
   ⟨12, .compressed 0x7582, .C_LDSP (4, r 11), .LOAD (32, r 2, r 11, false, 8)⟩,
   ⟨14, .compressed 0x6282, .C_LDSP (0, r 5), .LOAD (0, r 2, r 5, false, 8)⟩,
   ⟨16, .base 0x0005b303, .LOAD (0, r 11, r 6, false, 8), .LOAD (0, r 11, r 6, false, 8)⟩,
   ⟨20, .compressed 0x4381, .C_LI (0, r 7), .ITYPE (0, r 0, r 7, .ADDI)⟩,
   ⟨22, .base 0x04000e13, .ITYPE (64, r 0, r 28, .ADDI), .ITYPE (64, r 0, r 28, .ADDI)⟩,
   ⟨26, .base 0x03f2de93, .SHIFTIOP (63, r 5, r 29, .SRLI), .SHIFTIOP (63, r 5, r 29, .SRLI)⟩,
   ⟨30, .compressed 0x9296, .C_ADD (r 5, r 5), .RTYPE (r 5, r 5, r 5, .ADD)⟩,
   ⟨32, .compressed 0x939e, .C_ADD (r 7, r 7), .RTYPE (r 7, r 7, r 7, .ADD)⟩,
   ⟨34, .compressed 0x93f6, .C_ADD (r 7, r 29), .RTYPE (r 29, r 7, r 7, .ADD)⟩,
   ⟨36, .base 0x0063beb3, .RTYPE (r 6, r 7, r 29, .SLTU), .RTYPE (r 6, r 7, r 29, .SLTU)⟩,
   ⟨40, .compressed 0x1efd, .C_ADDI (-1, r 29), .ITYPE (-1, r 29, r 29, .ADDI)⟩,
   ⟨42, .base 0x006efeb3, .RTYPE (r 6, r 29, r 29, .AND), .RTYPE (r 6, r 29, r 29, .AND)⟩,
   ⟨46, .base 0x41d383b3, .RTYPE (r 29, r 7, r 7, .SUB), .RTYPE (r 29, r 7, r 7, .SUB)⟩,
   ⟨50, .compressed 0x1e7d, .C_ADDI (-1, r 28), .ITYPE (-1, r 28, r 28, .ADDI)⟩,
   ⟨52, .base 0xfe0e13e3, .BTYPE (-26, r 0, r 28, .BNE), .BTYPE (-26, r 0, r 28, .BNE)⟩,
   ⟨56, .base 0x0075b023, .STORE (0, r 7, r 11, 8), .STORE (0, r 7, r 11, 8)⟩,
   ⟨60, .compressed 0x70a2, .C_LDSP (5, r 1), .LOAD (40, r 2, r 1, false, 8)⟩,
   ⟨62, .compressed 0x6145, .C_ADDI16SP 3, .ITYPE (48, r 2, r 2, .ADDI)⟩,
   ⟨64, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image (imm : Relocation) : List UInt8 :=
  ((sites imm).flatMap (fun site => site.encoding.bytes)).map UInt8.ofBitVec

end Libp2p.RandomBelow.RISCV64
