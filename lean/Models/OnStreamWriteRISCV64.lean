import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnStreamWrite

noncomputable section

namespace Libp2p.OnStreamWrite.RISCV64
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
   ⟨20, .base 0x01058593, .ITYPE (16,r 11,r 11,.ADDI), .ITYPE (16,r 11,r 11,.ADDI)⟩,
   ⟨24, .base 0x03810613, .ITYPE (56,r 2,r 12,.ADDI), .ITYPE (56,r 2,r 12,.ADDI)⟩,
   ⟨28, .base 0xfa5ff0ef, .JAL (2097060,r 1), .JAL (2097060,r 1)⟩,
   ⟨32, .base 0x03813683, .LOAD (56,r 2,r 13,false,8), .LOAD (56,r 2,r 13,false,8)⟩,
   ⟨36, .base 0x06068463, .BTYPE (104,r 0,r 13,.BEQ), .BTYPE (104,r 0,r 13,.BEQ)⟩,
   ⟨40, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨44, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨48, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨52, .base 0x0186b703, .LOAD (24,r 13,r 14,false,8), .LOAD (24,r 13,r 14,false,8)⟩,
   ⟨56, .base 0x02877713, .ITYPE (40,r 14,r 14,.ANDI), .ITYPE (40,r 14,r 14,.ANDI)⟩,
   ⟨60, .base 0x04071863, .BTYPE (80,r 0,r 14,.BNE), .BTYPE (80,r 0,r 14,.BNE)⟩,
   ⟨64, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨68, .base 0x04e13023, .STORE (64,r 14,r 2,8), .STORE (64,r 14,r 2,8)⟩,
   ⟨72, .base 0x0185b703, .LOAD (24,r 11,r 14,false,8), .LOAD (24,r 11,r 14,false,8)⟩,
   ⟨76, .base 0x0686b783, .LOAD (104,r 13,r 15,false,8), .LOAD (104,r 13,r 15,false,8)⟩,
   ⟨80, .base 0x00e787b3, .RTYPE (r 14,r 15,r 15,.ADD), .RTYPE (r 14,r 15,r 15,.ADD)⟩,
   ⟨84, .base 0x2d053803, .LOAD (720,r 10,r 16,false,8), .LOAD (720,r 10,r 16,false,8)⟩,
   ⟨88, .base 0x00f86e63, .BTYPE (28,r 15,r 16,.BLTU), .BTYPE (28,r 15,r 16,.BLTU)⟩,
   ⟨92, .base 0x02013423, .STORE (40,r 0,r 2,8), .STORE (40,r 0,r 2,8)⟩,
   ⟨96, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨100, .base 0x02058613, .ITYPE (32,r 11,r 12,.ADDI), .ITYPE (32,r 11,r 12,.ADDI)⟩,
   ⟨104, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨108, .base 0x5340c0ef, .JAL (50484,r 1), .JAL (50484,r 1)⟩,
   ⟨112, .base 0x00050e63, .BTYPE (28,r 0,r 10,.BEQ), .BTYPE (28,r 0,r 10,.BEQ)⟩,
   ⟨116, .base 0x00400693, .ITYPE (4,r 0,r 13,.ADDI), .ITYPE (4,r 0,r 13,.ADDI)⟩,
   ⟨120, .base 0x04d13423, .STORE (72,r 13,r 2,8), .STORE (72,r 13,r 2,8)⟩,
   ⟨124, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨128, .base 0x03810593, .ITYPE (56,r 2,r 11,.ADDI), .ITYPE (56,r 2,r 11,.ADDI)⟩,
   ⟨132, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨136, .base 0x869ff0ef, .JAL (2095208,r 1), .JAL (2095208,r 1)⟩,
   ⟨140, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨144, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨148, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨152, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 156

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 13 => s.regs.get? .x13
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

def siteAt (index : Fin 39) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 39) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 39) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 39) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 39) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.OnStreamWrite.RISCV64
