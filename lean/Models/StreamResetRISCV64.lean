import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamReset

noncomputable section

namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
def sites : List Site :=
  [⟨0, .base 0xfe010113, .ITYPE (-32,r 2,r 2,.ADDI), .ITYPE (-32,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x0005b603, .LOAD (0,r 11,r 12,false,8), .LOAD (0,r 11,r 12,false,8)⟩,
   ⟨16, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨20, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨24, .base 0x05863283, .LOAD (88,r 12,r 5,false,8), .LOAD (88,r 12,r 5,false,8)⟩,
   ⟨28, .base 0xfff00313, .ITYPE (-1,r 0,r 6,.ADDI), .ITYPE (-1,r 0,r 6,.ADDI)⟩,
   ⟨32, .base 0x02628463, .BTYPE (40,r 6,r 5,.BEQ), .BTYPE (40,r 6,r 5,.BEQ)⟩,
   ⟨36, .base 0x00550333, .RTYPE (r 5,r 10,r 6,.ADD), .RTYPE (r 5,r 10,r 6,.ADD)⟩,
   ⟨40, .base 0x00033383, .LOAD (0,r 6,r 7,false,8), .LOAD (0,r 6,r 7,false,8)⟩,
   ⟨44, .base 0x04763c23, .STORE (88,r 7,r 12,8), .STORE (88,r 7,r 12,8)⟩,
   ⟨48, .base 0x00513823, .STORE (16,r 5,r 2,8), .STORE (16,r 5,r 2,8)⟩,
   ⟨52, .base 0x01010593, .ITYPE (16,r 2,r 11,.ADDI), .ITYPE (16,r 2,r 11,.ADDI)⟩,
   ⟨56, .base 0xb39f90ef, .JAL (-25800,r 1), .JAL (-25800,r 1)⟩,
   ⟨60, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨64, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨68, .base 0xfd5ff06f, .JAL (-44,r 0), .JAL (-44,r 0)⟩,
   ⟨72, .base 0x06563023, .STORE (96,r 5,r 12,8), .STORE (96,r 5,r 12,8)⟩,
   ⟨76, .base 0x06063423, .STORE (104,r 0,r 12,8), .STORE (104,r 0,r 12,8)⟩,
   ⟨80, .base 0x01863283, .LOAD (24,r 12,r 5,false,8), .LOAD (24,r 12,r 5,false,8)⟩,
   ⟨84, .base 0x0202e293, .ITYPE (32,r 5,r 5,.ORI), .ITYPE (32,r 5,r 5,.ORI)⟩,
   ⟨88, .base 0xf7f2f293, .ITYPE (-129,r 5,r 5,.ANDI), .ITYPE (-129,r 5,r 5,.ANDI)⟩,
   ⟨92, .base 0x00563c23, .STORE (24,r 5,r 12,8), .STORE (24,r 5,r 12,8)⟩,
   ⟨96, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨100, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨104, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨108, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

abbrev put := Discv5.RISCV64.LinuxRAM.put

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def executableExtent : Nat := 112

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 17 => s.regs.get? .x17
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 5 => s.regs.get? .x5
  | _ => none

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD (offset, src, _, _, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | .STORE (offset, _, src, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | _ => none⟩

def siteAt (index : Fin 28) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 28) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 28) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 28) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 28) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamReset.RISCV64
