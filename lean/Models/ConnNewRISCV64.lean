import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ConnNew

noncomputable section

namespace Libp2p.ConnNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfb010113, .ITYPE (4016,r 2,r 2,.ADDI), .ITYPE (4016,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨20, .base 0x00050593, .ITYPE (0,r 10,r 11,.ADDI), .ITYPE (0,r 10,r 11,.ADDI)⟩,
   ⟨24, .base 0x5105b683, .LOAD (1296,r 11,r 13,false,8), .LOAD (1296,r 11,r 13,false,8)⟩,
   ⟨28, .base 0x02d13423, .STORE (40,r 13,r 2,8), .STORE (40,r 13,r 2,8)⟩,
   ⟨32, .base 0x5185b683, .LOAD (1304,r 11,r 13,false,8), .LOAD (1304,r 11,r 13,false,8)⟩,
   ⟨36, .base 0x02d13823, .STORE (48,r 13,r 2,8), .STORE (48,r 13,r 2,8)⟩,
   ⟨40, .base 0x69000693, .ITYPE (1680,r 0,r 13,.ADDI), .ITYPE (1680,r 0,r 13,.ADDI)⟩,
   ⟨44, .base 0x02d13c23, .STORE (56,r 13,r 2,8), .STORE (56,r 13,r 2,8)⟩,
   ⟨48, .base 0x02810513, .ITYPE (40,r 2,r 10,.ADDI), .ITYPE (40,r 2,r 10,.ADDI)⟩,
   ⟨52, .base 0x9dcee0ef, .JAL (2023900,r 1), .JAL (2023900,r 1)⟩,
   ⟨56, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨60, .base 0x00063683, .LOAD (0,r 12,r 13,false,8), .LOAD (0,r 12,r 13,false,8)⟩,
   ⟨64, .base 0x0a068463, .BTYPE (168,r 0,r 13,.BEQ), .BTYPE (168,r 0,r 13,.BEQ)⟩,
   ⟨68, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨72, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨76, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨80, .base 0x40077713, .ITYPE (1024,r 14,r 14,.ANDI), .ITYPE (1024,r 14,r 14,.ANDI)⟩,
   ⟨84, .base 0x04071c63, .BTYPE (88,r 0,r 14,.BNE), .BTYPE (88,r 0,r 14,.BNE)⟩,
   ⟨88, .base 0x00010737, .UTYPE (16,r 14,.LUI), .UTYPE (16,r 14,.LUI)⟩,
   ⟨92, .base 0x01070713, .ITYPE (16,r 14,r 14,.ADDI), .ITYPE (16,r 14,r 14,.ADDI)⟩,
   ⟨96, .base 0x04e13023, .STORE (64,r 14,r 2,8), .STORE (64,r 14,r 2,8)⟩,
   ⟨100, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨104, .base 0x04810613, .ITYPE (72,r 2,r 12,.ADDI), .ITYPE (72,r 2,r 12,.ADDI)⟩,
   ⟨108, .base 0xeb5ff0ef, .JAL (2096820,r 1), .JAL (2096820,r 1)⟩,
   ⟨112, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨116, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨120, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨124, .base 0x00063683, .LOAD (0,r 12,r 13,false,8), .LOAD (0,r 12,r 13,false,8)⟩,
   ⟨128, .base 0x04813703, .LOAD (72,r 2,r 14,false,8), .LOAD (72,r 2,r 14,false,8)⟩,
   ⟨132, .base 0x02071063, .BTYPE (32,r 0,r 14,.BNE), .BTYPE (32,r 0,r 14,.BNE)⟩,
   ⟨136, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨140, .base 0x0006b703, .LOAD (0,r 13,r 14,false,8), .LOAD (0,r 13,r 14,false,8)⟩,
   ⟨144, .base 0x02071713, .SHIFTIOP (32,r 14,r 14,.SLLI), .SHIFTIOP (32,r 14,r 14,.SLLI)⟩,
   ⟨148, .base 0x02075713, .SHIFTIOP (32,r 14,r 14,.SRLI), .SHIFTIOP (32,r 14,r 14,.SRLI)⟩,
   ⟨152, .base 0x00e6b023, .STORE (0,r 14,r 13,8), .STORE (0,r 14,r 13,8)⟩,
   ⟨156, .base 0x00063023, .STORE (0,r 0,r 12,8), .STORE (0,r 0,r 12,8)⟩,
   ⟨160, .base 0x0480006f, .JAL (72,r 0), .JAL (72,r 0)⟩,
   ⟨164, .base 0x00d507b3, .RTYPE (r 13,r 10,r 15,.ADD), .RTYPE (r 13,r 10,r 15,.ADD)⟩,
   ⟨168, .base 0x08e7b023, .STORE (128,r 14,r 15,8), .STORE (128,r 14,r 15,8)⟩,
   ⟨172, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨176, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨180, .base 0x00e6b423, .STORE (8,r 14,r 13,8), .STORE (8,r 14,r 13,8)⟩,
   ⟨184, .base 0xfff00713, .ITYPE (4095,r 0,r 14,.ADDI), .ITYPE (4095,r 0,r 14,.ADDI)⟩,
   ⟨188, .base 0x00e6b823, .STORE (16,r 14,r 13,8), .STORE (16,r 14,r 13,8)⟩,
   ⟨192, .base 0x5ee6b823, .STORE (1520,r 14,r 13,8), .STORE (1520,r 14,r 13,8)⟩,
   ⟨196, .base 0x5ae6bc23, .STORE (1464,r 14,r 13,8), .STORE (1464,r 14,r 13,8)⟩,
   ⟨200, .base 0x60e6b423, .STORE (1544,r 14,r 13,8), .STORE (1544,r 14,r 13,8)⟩,
   ⟨204, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨208, .base 0x2c053783, .LOAD (704,r 10,r 15,false,8), .LOAD (704,r 10,r 15,false,8)⟩,
   ⟨212, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨216, .base 0x04e6b023, .STORE (64,r 14,r 13,8), .STORE (64,r 14,r 13,8)⟩,
   ⟨220, .base 0x63053703, .LOAD (1584,r 10,r 14,false,8), .LOAD (1584,r 10,r 14,false,8)⟩,
   ⟨224, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨228, .base 0x62e53823, .STORE (1584,r 14,r 10,8), .STORE (1584,r 14,r 10,8)⟩,
   ⟨232, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨236, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨240, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨244, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 248

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 15 => s.regs.get? .x15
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

def siteAt (index : Fin 62) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 62) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 62) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 62) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 62) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ConnNew.RISCV64
