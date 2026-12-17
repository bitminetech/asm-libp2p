import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamKill

noncomputable section

namespace Libp2p.StreamKill.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xff010113, .ITYPE (4080,r 2,r 2,.ADDI), .ITYPE (4080,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨12, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨16, .base 0x0186b703, .LOAD (24,r 13,r 14,false,8), .LOAD (24,r 13,r 14,false,8)⟩,
   ⟨20, .base 0x0206b783, .LOAD (32,r 13,r 15,false,8), .LOAD (32,r 13,r 15,false,8)⟩,
   ⟨24, .base 0x00063803, .LOAD (0,r 12,r 16,false,8), .LOAD (0,r 12,r 16,false,8)⟩,
   ⟨28, .base 0x00863883, .LOAD (8,r 12,r 17,false,8), .LOAD (8,r 12,r 17,false,8)⟩,
   ⟨32, .base 0x01063283, .LOAD (16,r 12,r 5,false,8), .LOAD (16,r 12,r 5,false,8)⟩,
   ⟨36, .base 0x005888b3, .RTYPE (r 5,r 17,r 17,.ADD), .RTYPE (r 5,r 17,r 17,.ADD)⟩,
   ⟨40, .base 0x41180833, .RTYPE (r 17,r 16,r 16,.SUB), .RTYPE (r 17,r 16,r 16,.SUB)⟩,
   ⟨44, .base 0x011608b3, .RTYPE (r 17,r 12,r 17,.ADD), .RTYPE (r 17,r 12,r 17,.ADD)⟩,
   ⟨48, .base 0x00300313, .ITYPE (3,r 0,r 6,.ADDI), .ITYPE (3,r 0,r 6,.ADDI)⟩,
   ⟨52, .base 0x02679663, .BTYPE (44,r 6,r 15,.BNE), .BTYPE (44,r 6,r 15,.BNE)⟩,
   ⟨56, .base 0x08077393, .ITYPE (128,r 14,r 7,.ANDI), .ITYPE (128,r 14,r 7,.ANDI)⟩,
   ⟨60, .base 0x06038263, .BTYPE (100,r 0,r 7,.BEQ), .BTYPE (100,r 0,r 7,.BEQ)⟩,
   ⟨64, .base 0x05077393, .ITYPE (80,r 14,r 7,.ANDI), .ITYPE (80,r 14,r 7,.ANDI)⟩,
   ⟨68, .base 0x05000e13, .ITYPE (80,r 0,r 28,.ADDI), .ITYPE (80,r 0,r 28,.ADDI)⟩,
   ⟨72, .base 0x05c38c63, .BTYPE (88,r 28,r 7,.BEQ), .BTYPE (88,r 28,r 7,.BEQ)⟩,
   ⟨76, .base 0x01800313, .ITYPE (24,r 0,r 6,.ADDI), .ITYPE (24,r 0,r 6,.ADDI)⟩,
   ⟨80, .base 0x04686863, .BTYPE (80,r 6,r 16,.BLTU), .BTYPE (80,r 6,r 16,.BLTU)⟩,
   ⟨84, .base 0x0a05b383, .LOAD (160,r 11,r 7,false,8), .LOAD (160,r 11,r 7,false,8)⟩,
   ⟨88, .base 0x00f00e13, .ITYPE (15,r 0,r 28,.ADDI), .ITYPE (15,r 0,r 28,.ADDI)⟩,
   ⟨92, .base 0x0300006f, .JAL (48,r 0), .JAL (48,r 0)⟩,
   ⟨96, .base 0x04079063, .BTYPE (64,r 0,r 15,.BNE), .BTYPE (64,r 0,r 15,.BNE)⟩,
   ⟨100, .base 0x00177393, .ITYPE (1,r 14,r 7,.ANDI), .ITYPE (1,r 14,r 7,.ANDI)⟩,
   ⟨104, .base 0x02038c63, .BTYPE (56,r 0,r 7,.BEQ), .BTYPE (56,r 0,r 7,.BEQ)⟩,
   ⟨108, .base 0x1606b783, .LOAD (352,r 13,r 15,false,8), .LOAD (352,r 13,r 15,false,8)⟩,
   ⟨112, .base 0x02679863, .BTYPE (48,r 6,r 15,.BNE), .BTYPE (48,r 6,r 15,.BNE)⟩,
   ⟨116, .base 0x02000313, .ITYPE (32,r 0,r 6,.ADDI), .ITYPE (32,r 0,r 6,.ADDI)⟩,
   ⟨120, .base 0x02686463, .BTYPE (40,r 6,r 16,.BLTU), .BTYPE (40,r 6,r 16,.BLTU)⟩,
   ⟨124, .base 0x0306b383, .LOAD (48,r 13,r 7,false,8), .LOAD (48,r 13,r 7,false,8)⟩,
   ⟨128, .base 0x0a85be03, .LOAD (168,r 11,r 28,false,8), .LOAD (168,r 11,r 28,false,8)⟩,
   ⟨132, .base 0x01c8bc23, .STORE (24,r 28,r 17,8), .STORE (24,r 28,r 17,8)⟩,
   ⟨136, .base 0x00c00e13, .ITYPE (12,r 0,r 28,.ADDI), .ITYPE (12,r 0,r 28,.ADDI)⟩,
   ⟨140, .base 0x006282b3, .RTYPE (r 6,r 5,r 5,.ADD), .RTYPE (r 6,r 5,r 5,.ADD)⟩,
   ⟨144, .base 0x00563823, .STORE (16,r 5,r 12,8), .STORE (16,r 5,r 12,8)⟩,
   ⟨148, .base 0x0068b023, .STORE (0,r 6,r 17,8), .STORE (0,r 6,r 17,8)⟩,
   ⟨152, .base 0x01c8b423, .STORE (8,r 28,r 17,8), .STORE (8,r 28,r 17,8)⟩,
   ⟨156, .base 0x0078b823, .STORE (16,r 7,r 17,8), .STORE (16,r 7,r 17,8)⟩,
   ⟨160, .base 0xe31ff0ef, .JAL (2096688,r 1), .JAL (2096688,r 1)⟩,
   ⟨164, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨168, .base 0x01010113, .ITYPE (16,r 2,r 2,.ADDI), .ITYPE (16,r 2,r 2,.ADDI)⟩,
   ⟨172, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 176

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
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

def siteAt (index : Fin 44) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 44) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 44) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 44) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 44) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamKill.RISCV64
