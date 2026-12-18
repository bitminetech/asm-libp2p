import Models.MplexHeaderRISCV64
import UpstreamSHA.Models.RISCV64SHA256Image
import Reference.PeerIdProto

namespace Libp2p.PeerIdProto.RISCV64

open LeanRV64D
open VarintLength.RISCV64 (Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

private abbrev r : BitVec 5 → regidx := .Regidx

abbrev Relocation := BitVec 20

def sha (base : Word) (imm : Relocation) := base + 104 + (jumpOffset imm).signExtend 64

def linux : Relocation := 20876
def calleeImage := Crypto.RISCV64.image.toList

def sites (imm : Relocation) : List Site :=
  [⟨0, .compressed 0x1141, .C_ADDI (-16, r 2), .ITYPE (-16, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe406, .C_SDSP (1, r 1), .STORE (8, r 1, r 2, 8)⟩,
   ⟨4, .base 0x01053283, .LOAD (16, r 10, r 5, false, 8), .LOAD (16, r 10, r 5, false, 8)⟩,
   ⟨8, .base 0x02a00313, .ITYPE (42, r 0, r 6, .ADDI), .ITYPE (42, r 0, r 6, .ADDI)⟩,
   ⟨12, .base 0x04536263, .BTYPE (68, r 5, r 6, .BLTU), .BTYPE (68, r 5, r 6, .BLTU)⟩,
   ⟨16, .base 0x03829293, .SHIFTIOP (56, r 5, r 5, .SLLI), .SHIFTIOP (56, r 5, r 5, .SLLI)⟩,
   ⟨20, .base 0x0055b023, .STORE (0, r 5, r 11, 8), .STORE (0, r 5, r 11, 8)⟩,
   ⟨24, .base 0x01853283, .LOAD (24, r 10, r 5, false, 8), .LOAD (24, r 10, r 5, false, 8)⟩,
   ⟨28, .base 0x0055b423, .STORE (8, r 5, r 11, 8), .STORE (8, r 5, r 11, 8)⟩,
   ⟨32, .base 0x02053283, .LOAD (32, r 10, r 5, false, 8), .LOAD (32, r 10, r 5, false, 8)⟩,
   ⟨36, .base 0x0055b823, .STORE (16, r 5, r 11, 8), .STORE (16, r 5, r 11, 8)⟩,
   ⟨40, .base 0x02853283, .LOAD (40, r 10, r 5, false, 8), .LOAD (40, r 10, r 5, false, 8)⟩,
   ⟨44, .base 0x0055bc23, .STORE (24, r 5, r 11, 8), .STORE (24, r 5, r 11, 8)⟩,
   ⟨48, .base 0x03053283, .LOAD (48, r 10, r 5, false, 8), .LOAD (48, r 10, r 5, false, 8)⟩,
   ⟨52, .base 0x0255b023, .STORE (32, r 5, r 11, 8), .STORE (32, r 5, r 11, 8)⟩,
   ⟨56, .base 0x03853283, .LOAD (56, r 10, r 5, false, 8), .LOAD (56, r 10, r 5, false, 8)⟩,
   ⟨60, .base 0x0255b423, .STORE (40, r 5, r 11, 8), .STORE (40, r 5, r 11, 8)⟩,
   ⟨64, .base 0x04053283, .LOAD (64, r 10, r 5, false, 8), .LOAD (64, r 10, r 5, false, 8)⟩,
   ⟨68, .base 0x0255b823, .STORE (48, r 5, r 11, 8), .STORE (48, r 5, r 11, 8)⟩,
   ⟨72, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨76, .base 0x0200006f, .JAL (32, r 0), .JAL (32, r 0)⟩,
   ⟨80, .base 0x02000293, .ITYPE (32, r 0, r 5, .ADDI), .ITYPE (32, r 0, r 5, .ADDI)⟩,
   ⟨84, .base 0x00829293, .SHIFTIOP (8, r 5, r 5, .SLLI), .SHIFTIOP (8, r 5, r 5, .SLLI)⟩,
   ⟨88, .base 0x01228293, .ITYPE (18, r 5, r 5, .ADDI), .ITYPE (18, r 5, r 5, .ADDI)⟩,
   ⟨92, .base 0x03029293, .SHIFTIOP (48, r 5, r 5, .SLLI), .SHIFTIOP (48, r 5, r 5, .SLLI)⟩,
   ⟨96, .base 0x0055b023, .STORE (0, r 5, r 11, 8), .STORE (0, r 5, r 11, 8)⟩,
   ⟨100, .base 0x00858593, .ITYPE (8, r 11, r 11, .ADDI), .ITYPE (8, r 11, r 11, .ADDI)⟩,
   ⟨104, .base (jumpWord imm), .JAL (jumpOffset imm, r 1), .JAL (jumpOffset imm, r 1)⟩,
   ⟨108, .compressed 0x60a2, .C_LDSP (1, r 1), .LOAD (8, r 2, r 1, false, 8)⟩,
   ⟨110, .compressed 0x0141, .C_ADDI (16, r 2), .ITYPE (16, r 2, r 2, .ADDI)⟩,
   ⟨112, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image (imm : Relocation) : List UInt8 :=
  ((sites imm).flatMap (fun site => site.encoding.bytes)).map UInt8.ofBitVec

end Libp2p.PeerIdProto.RISCV64
