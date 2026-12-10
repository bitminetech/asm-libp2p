import Models.NoiseNonce
import Models.VarintLengthRISCV64
import Proofs.Baseline

noncomputable section

namespace Libp2p.NoiseNonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine Encoding Site DecodeProfile Observation patchByte patchWord
  OrdinaryWordWrite encodingAt expand executeScalar executeLeaf retireDecoded granulesAt)
private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x02029313, .SHIFTIOP (32, r 5, r 6, .SLLI), .SHIFTIOP (32, r 5, r 6, .SLLI)⟩,
   ⟨8, .base 0x0065b023, .STORE (0, r 6, r 11, 8), .STORE (0, r 6, r 11, 8)⟩,
   ⟨12, .base 0x0202d293, .SHIFTIOP (32, r 5, r 5, .SRLI), .SHIFTIOP (32, r 5, r 5, .SRLI)⟩,
   ⟨16, .base 0x0055b423, .STORE (8, r 5, r 11, 8), .STORE (8, r 5, r 11, 8)⟩,
   ⟨20, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨22, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) :=
  [0x83, 0x32, 0x05, 0x00, 0x13, 0x93, 0x02, 0x02, 0x23, 0xb0, 0x65, 0x00,
   0x93, 0xd2, 0x02, 0x02, 0x23, 0xb4, 0x55, 0x00, 0x01, 0x45, 0x82, 0x80]

/-- The compressed return may fetch a four-byte word starting at its address. -/
def executableExtent : Nat := 26

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD _ => s.regs.get? .x10
    | .STORE (imm, _, _, _) => (s.regs.get? .x11).map (· + imm.signExtend 64)
    | _ => none⟩

def siteAt (index : Fin 7) : Site := sites[index.val]'(by exact index.isLt)

def sitePC (base : BitVec 64) (index : Fin 7) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 7) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 7) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def writeAdvanced (base : BitVec 64) (index : Fin 7) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

/-- Each replay step records actual Sail fetch, decode and retirement. -/
inductive Replay (base : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Replay base s [] s
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Replay base after tail final) :
      Replay base before (observe base site before :: tail) final

/-- A fetched trace stops on the first visit to the caller return PC. -/
inductive FirstReturn (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) (returned : state.regs.get? .PC = some stop) : FirstReturn base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : FirstReturn base stop after tail final) :
      FirstReturn base stop before (observe base site before :: tail) final


def event (base : Address) (i : Fin 7) (data : Option Address) : Observation :=
  ⟨sitePC base i, granulesAt (sitePC base i) (siteAt i).encoding, data⟩

def trace (base input output : Address) : List Observation :=
  [event base 0 (some input), event base 1 none, event base 2 (some output),
   event base 3 none, event base 4 (some (output + 8)), event base 5 none, event base 6 none]

end Libp2p.NoiseNonce.RISCV64
