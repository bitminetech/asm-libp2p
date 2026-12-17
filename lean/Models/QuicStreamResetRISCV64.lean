import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.QuicStreamReset

noncomputable section

namespace Libp2p.QuicStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xff010113, .ITYPE (4080,r 2,r 2,.ADDI), .ITYPE (4080,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x52853683, .LOAD (1320,r 10,r 13,false,8), .LOAD (1320,r 10,r 13,false,8)⟩,
   ⟨12, .base 0x0b85b703, .LOAD (184,r 11,r 14,false,8), .LOAD (184,r 11,r 14,false,8)⟩,
   ⟨16, .base 0x06d77463, .BTYPE (104,r 13,r 14,.BGEU), .BTYPE (104,r 13,r 14,.BGEU)⟩,
   ⟨20, .base 0x0c05b703, .LOAD (192,r 11,r 14,false,8), .LOAD (192,r 11,r 14,false,8)⟩,
   ⟨24, .base 0x06d77063, .BTYPE (96,r 13,r 14,.BGEU), .BTYPE (96,r 13,r 14,.BGEU)⟩,
   ⟨28, .base 0x0c85b703, .LOAD (200,r 11,r 14,false,8), .LOAD (200,r 11,r 14,false,8)⟩,
   ⟨32, .base 0x04070c63, .BTYPE (88,r 0,r 14,.BEQ), .BTYPE (88,r 0,r 14,.BEQ)⟩,
   ⟨36, .base 0x0d05b703, .LOAD (208,r 11,r 14,false,8), .LOAD (208,r 11,r 14,false,8)⟩,
   ⟨40, .base 0x0b05b783, .LOAD (176,r 11,r 15,false,8), .LOAD (176,r 11,r 15,false,8)⟩,
   ⟨44, .base 0x04f71663, .BTYPE (76,r 15,r 14,.BNE), .BTYPE (76,r 15,r 14,.BNE)⟩,
   ⟨48, .base 0x5e053803, .LOAD (1504,r 10,r 16,false,8), .LOAD (1504,r 10,r 16,false,8)⟩,
   ⟨52, .base 0x01050833, .RTYPE (r 16,r 10,r 16,.ADD), .RTYPE (r 16,r 10,r 16,.ADD)⟩,
   ⟨56, .base 0x00083883, .LOAD (0,r 16,r 17,false,8), .LOAD (0,r 16,r 17,false,8)⟩,
   ⟨60, .base 0x01083283, .LOAD (16,r 16,r 5,false,8), .LOAD (16,r 16,r 5,false,8)⟩,
   ⟨64, .base 0x405888b3, .RTYPE (r 5,r 17,r 17,.SUB), .RTYPE (r 5,r 17,r 17,.SUB)⟩,
   ⟨68, .base 0x03800313, .ITYPE (56,r 0,r 6,.ADDI), .ITYPE (56,r 0,r 6,.ADDI)⟩,
   ⟨72, .base 0x0268e663, .BTYPE (44,r 6,r 17,.BLTU), .BTYPE (44,r 6,r 17,.BLTU)⟩,
   ⟨76, .base 0x005803b3, .RTYPE (r 5,r 16,r 7,.ADD), .RTYPE (r 5,r 16,r 7,.ADD)⟩,
   ⟨80, .base 0x01838393, .ITYPE (24,r 7,r 7,.ADDI), .ITYPE (24,r 7,r 7,.ADDI)⟩,
   ⟨84, .base 0x02028293, .ITYPE (32,r 5,r 5,.ADDI), .ITYPE (32,r 5,r 5,.ADDI)⟩,
   ⟨88, .base 0x00583823, .STORE (16,r 5,r 16,8), .STORE (16,r 5,r 16,8)⟩,
   ⟨92, .base 0x02000e13, .ITYPE (32,r 0,r 28,.ADDI), .ITYPE (32,r 0,r 28,.ADDI)⟩,
   ⟨96, .base 0x01c3b023, .STORE (0,r 28,r 7,8), .STORE (0,r 28,r 7,8)⟩,
   ⟨100, .base 0x00600e13, .ITYPE (6,r 0,r 28,.ADDI), .ITYPE (6,r 0,r 28,.ADDI)⟩,
   ⟨104, .base 0x01c3b423, .STORE (8,r 28,r 7,8), .STORE (8,r 28,r 7,8)⟩,
   ⟨108, .base 0x00f3b823, .STORE (16,r 15,r 7,8), .STORE (16,r 15,r 7,8)⟩,
   ⟨112, .base 0x0003bc23, .STORE (24,r 0,r 7,8), .STORE (24,r 0,r 7,8)⟩,
   ⟨116, .base 0xf7dfe0ef, .JAL (2092924,r 1), .JAL (2092924,r 1)⟩,
   ⟨120, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨124, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨128, .base 0x01010113, .ITYPE (16,r 2,r 2,.ADDI), .ITYPE (16,r 2,r 2,.ADDI)⟩,
   ⟨132, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 136

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 17 => s.regs.get? .x17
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

def siteAt (index : Fin 34) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 34) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 34) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 34) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 34) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.QuicStreamReset.RISCV64
