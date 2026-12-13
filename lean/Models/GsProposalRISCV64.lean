import Models.BehaviourPenaltyRISCV64
import Models.QEventRISCV64
import Reference.GsProposal

noncomputable section

namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x28053283, .LOAD (640, r 10, r 5, false, 8), .LOAD (640, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x2b053303, .LOAD (688, r 10, r 6, false, 8), .LOAD (688, r 10, r 6, false, 8)⟩,
   ⟨8, .base 0x0005b383, .LOAD (0, r 11, r 7, false, 8), .LOAD (0, r 11, r 7, false, 8)⟩,
   ⟨12, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨14, .base 0x0072b333, .RTYPE (r 7, r 5, r 6, .SLTU), .RTYPE (r 7, r 5, r 6, .SLTU)⟩,
   ⟨18, .compressed 0x137d, .C_ADDI (-1, r 6), .ITYPE (-1, r 6, r 6, .ADDI)⟩,
   ⟨20, .base 0x407282b3, .RTYPE (r 7, r 5, r 5, .SUB), .RTYPE (r 7, r 5, r 5, .SUB)⟩,
   ⟨24, .base 0x0062f2b3, .RTYPE (r 6, r 5, r 5, .AND), .RTYPE (r 6, r 5, r 5, .AND)⟩,
   ⟨28, .compressed 0x0292, .C_SLLI (4, r 5), .SHIFTIOP (4, r 5, r 5, .SLLI)⟩,
   ⟨30, .base 0x00000317, .UTYPE (0, r 6, .AUIPC), .UTYPE (0, r 6, .AUIPC)⟩,
   ⟨34, .base 0x02230313, .ITYPE (34, r 6, r 6, .ADDI), .ITYPE (34, r 6, r 6, .ADDI)⟩,
   ⟨38, .compressed 0x9316, .C_ADD (r 6, r 5), .RTYPE (r 5, r 6, r 6, .ADD)⟩,
   ⟨40, .base 0x00033383, .LOAD (0, r 6, r 7, false, 8), .LOAD (0, r 6, r 7, false, 8)⟩,
   ⟨44, .base 0x00833e03, .LOAD (8, r 6, r 28, false, 8), .LOAD (8, r 6, r 28, false, 8)⟩,
   ⟨48, .base 0x00763023, .STORE (0, r 7, r 12, 8), .STORE (0, r 7, r 12, 8)⟩,
   ⟨52, .base 0x01c63423, .STORE (8, r 28, r 12, 8), .STORE (8, r 28, r 12, 8)⟩,
   ⟨56, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨58, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def literalOffset : Nat := 64
def executableExtent : Nat := 62

def siteAt (i : Fin 18) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 18) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

abbrev expand := BehaviourPenalty.RISCV64.expand
abbrev execute := BehaviourPenalty.RISCV64.executeLeaf
abbrev retireDecoded := BehaviourPenalty.RISCV64.retireDecoded

def fetchedStep (base : BitVec 64) (i : Fin 18) (s t : Machine) : Prop :=
  let current := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (QEvent.RISCV64.Encoding.fetchResult current.encoding) s ∧
    current.encoding.decode.run s = .ok current.instr s ∧
    (retireDecoded current.encoding.width current.instr).run s = .ok true t

end Libp2p.GsProposal.RISCV64
