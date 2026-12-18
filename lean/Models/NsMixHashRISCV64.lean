import Models.MplexHeaderRISCV64
import UpstreamSHA.Models.RISCV64SHA256Image
import Reference.NsMixHash

namespace Libp2p.NsMixHash.RISCV64

open LeanRV64D
open VarintLength.RISCV64 (Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

private abbrev r : BitVec 5 → regidx := .Regidx

abbrev Relocation := BitVec 20

def sha (base : Word) (imm : Relocation) := base + 36 + (jumpOffset imm).signExtend 64

def linux : Relocation := 47518
def calleeImage := Crypto.RISCV64.image.toList

def sites (imm : Relocation) : List Site :=
  [⟨0, .compressed 0x1141, .C_ADDI (-16, r 2), .ITYPE (-16, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe406, .C_SDSP (1, r 1), .STORE (8, r 1, r 2, 8)⟩,
   ⟨4, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8), .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨8, .base 0x00553c23, .STORE (24, r 5, r 10, 8), .STORE (24, r 5, r 10, 8)⟩,
   ⟨12, .base 0x0085b283, .LOAD (8, r 11, r 5, false, 8), .LOAD (8, r 11, r 5, false, 8)⟩,
   ⟨16, .base 0x02553023, .STORE (32, r 5, r 10, 8), .STORE (32, r 5, r 10, 8)⟩,
   ⟨20, .base 0x0105b283, .LOAD (16, r 11, r 5, false, 8), .LOAD (16, r 11, r 5, false, 8)⟩,
   ⟨24, .base 0x02553423, .STORE (40, r 5, r 10, 8), .STORE (40, r 5, r 10, 8)⟩,
   ⟨28, .base 0x0185b283, .LOAD (24, r 11, r 5, false, 8), .LOAD (24, r 11, r 5, false, 8)⟩,
   ⟨32, .base 0x02553823, .STORE (48, r 5, r 10, 8), .STORE (48, r 5, r 10, 8)⟩,
   ⟨36, .base (jumpWord imm), .JAL (jumpOffset imm, r 1), .JAL (jumpOffset imm, r 1)⟩,
   ⟨40, .compressed 0x60a2, .C_LDSP (1, r 1), .LOAD (8, r 2, r 1, false, 8)⟩,
   ⟨42, .compressed 0x0141, .C_ADDI (16, r 2), .ITYPE (16, r 2, r 2, .ADDI)⟩,
   ⟨44, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image (imm : Relocation) : List UInt8 :=
  ((sites imm).flatMap (fun site => site.encoding.bytes)).map UInt8.ofBitVec

end Libp2p.NsMixHash.RISCV64
