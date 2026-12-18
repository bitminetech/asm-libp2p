import Models.MplexHeaderRISCV64
import UpstreamSHA.Models.RISCV64SHA256Image
import Reference.Reseed

namespace Libp2p.Reseed.RISCV64

open LeanRV64D
open VarintLength.RISCV64 (Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

private abbrev r : BitVec 5 → regidx := .Regidx

abbrev Relocation := BitVec 20

def sha (base : Word) (imm : Relocation) := base + 70 + (jumpOffset imm).signExtend 64

def linux : Relocation := 49861
def calleeImage := Crypto.RISCV64.image.toList

def sites (imm : Relocation) : List Site :=
  [⟨0, .compressed 0x711d, .C_ADDI16SP (-6), .ITYPE (-96, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xec86, .C_SDSP (11, r 1), .STORE (88, r 1, r 2, 8)⟩,
   ⟨4, .base 0x05800293, .ITYPE (88, r 0, r 5, .ADDI), .ITYPE (88, r 0, r 5, .ADDI)⟩,
   ⟨8, .compressed 0xe016, .C_SDSP (0, r 5), .STORE (0, r 5, r 2, 8)⟩,
   ⟨10, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨12, .compressed 0xe416, .C_SDSP (1, r 5), .STORE (8, r 5, r 2, 8)⟩,
   ⟨14, .base 0x04000293, .ITYPE (64, r 0, r 5, .ADDI), .ITYPE (64, r 0, r 5, .ADDI)⟩,
   ⟨18, .compressed 0xe816, .C_SDSP (2, r 5), .STORE (16, r 5, r 2, 8)⟩,
   ⟨20, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8), .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨24, .compressed 0xec16, .C_SDSP (3, r 5), .STORE (24, r 5, r 2, 8)⟩,
   ⟨26, .base 0x0085b283, .LOAD (8, r 11, r 5, false, 8), .LOAD (8, r 11, r 5, false, 8)⟩,
   ⟨30, .compressed 0xf016, .C_SDSP (4, r 5), .STORE (32, r 5, r 2, 8)⟩,
   ⟨32, .base 0x0105b283, .LOAD (16, r 11, r 5, false, 8), .LOAD (16, r 11, r 5, false, 8)⟩,
   ⟨36, .compressed 0xf416, .C_SDSP (5, r 5), .STORE (40, r 5, r 2, 8)⟩,
   ⟨38, .base 0x0185b283, .LOAD (24, r 11, r 5, false, 8), .LOAD (24, r 11, r 5, false, 8)⟩,
   ⟨42, .compressed 0xf816, .C_SDSP (6, r 5), .STORE (48, r 5, r 2, 8)⟩,
   ⟨44, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨48, .compressed 0xfc16, .C_SDSP (7, r 5), .STORE (56, r 5, r 2, 8)⟩,
   ⟨50, .base 0x00853283, .LOAD (8, r 10, r 5, false, 8), .LOAD (8, r 10, r 5, false, 8)⟩,
   ⟨54, .compressed 0xe096, .C_SDSP (8, r 5), .STORE (64, r 5, r 2, 8)⟩,
   ⟨56, .base 0x01053283, .LOAD (16, r 10, r 5, false, 8), .LOAD (16, r 10, r 5, false, 8)⟩,
   ⟨60, .compressed 0xe496, .C_SDSP (9, r 5), .STORE (72, r 5, r 2, 8)⟩,
   ⟨62, .base 0x01853283, .LOAD (24, r 10, r 5, false, 8), .LOAD (24, r 10, r 5, false, 8)⟩,
   ⟨66, .compressed 0xe896, .C_SDSP (10, r 5), .STORE (80, r 5, r 2, 8)⟩,
   ⟨68, .compressed 0x850a, .C_MV (r 10, r 2), .RTYPE (r 2, r 0, r 10, .ADD)⟩,
   ⟨70, .base (jumpWord imm), .JAL (jumpOffset imm, r 1), .JAL (jumpOffset imm, r 1)⟩,
   ⟨74, .compressed 0x60e6, .C_LDSP (11, r 1), .LOAD (88, r 2, r 1, false, 8)⟩,
   ⟨76, .compressed 0x6125, .C_ADDI16SP 6, .ITYPE (96, r 2, r 2, .ADDI)⟩,
   ⟨78, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image (imm : Relocation) : List UInt8 :=
  ((sites imm).flatMap (fun site => site.encoding.bytes)).map UInt8.ofBitVec

end Libp2p.Reseed.RISCV64
