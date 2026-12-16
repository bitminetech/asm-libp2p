import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GSRpc

noncomputable section

namespace Libp2p.GSRpc.RISCV64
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
   ⟨12, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨16, .base 0x0105b603, .LOAD (16,r 11,r 12,false,8), .LOAD (16,r 11,r 12,false,8)⟩,
   ⟨20, .base 0x00160693, .ITYPE (1,r 12,r 13,.ADDI), .ITYPE (1,r 12,r 13,.ADDI)⟩,
   ⟨24, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨28, .base 0x00765613, .SHIFTIOP (7,r 12,r 12,.SRLI), .SHIFTIOP (7,r 12,r 12,.SRLI)⟩,
   ⟨32, .base 0xfe061ce3, .BTYPE (-8,r 0,r 12,.BNE), .BTYPE (-8,r 0,r 12,.BNE)⟩,
   ⟨36, .base 0x02d5b023, .STORE (32,r 13,r 11,8), .STORE (32,r 13,r 11,8)⟩,
   ⟨40, .base 0x00068613, .ITYPE (0,r 13,r 12,.ADDI), .ITYPE (0,r 13,r 12,.ADDI)⟩,
   ⟨44, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨48, .base 0x00765613, .SHIFTIOP (7,r 12,r 12,.SRLI), .SHIFTIOP (7,r 12,r 12,.SRLI)⟩,
   ⟨52, .base 0xfe061ce3, .BTYPE (-8,r 0,r 12,.BNE), .BTYPE (-8,r 0,r 12,.BNE)⟩,
   ⟨56, .base 0x00d5b423, .STORE (8,r 13,r 11,8), .STORE (8,r 13,r 11,8)⟩,
   ⟨60, .base 0xa65ff0ef, .JAL (-1436,r 1), .JAL (-1436,r 1)⟩,
   ⟨64, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨68, .base 0x0005b603, .LOAD (0,r 11,r 12,false,8), .LOAD (0,r 11,r 12,false,8)⟩,
   ⟨72, .base 0x06060a63, .BTYPE (116,r 0,r 12,.BEQ), .BTYPE (116,r 0,r 12,.BEQ)⟩,
   ⟨76, .base 0x00813683, .LOAD (8,r 2,r 13,false,8), .LOAD (8,r 2,r 13,false,8)⟩,
   ⟨80, .base 0x01860613, .ITYPE (24,r 12,r 12,.ADDI), .ITYPE (24,r 12,r 12,.ADDI)⟩,
   ⟨84, .base 0x00c68633, .RTYPE (r 12,r 13,r 12,.ADD), .RTYPE (r 12,r 13,r 12,.ADD)⟩,
   ⟨88, .base 0x0205b703, .LOAD (32,r 11,r 14,false,8), .LOAD (32,r 11,r 14,false,8)⟩,
   ⟨92, .base 0x08000813, .ITYPE (128,r 0,r 16,.ADDI), .ITYPE (128,r 0,r 16,.ADDI)⟩,
   ⟨96, .base 0x01076c63, .BTYPE (24,r 16,r 14,.BLTU), .BTYPE (24,r 16,r 14,.BLTU)⟩,
   ⟨100, .base 0x08076793, .ITYPE (128,r 14,r 15,.ORI), .ITYPE (128,r 14,r 15,.ORI)⟩,
   ⟨104, .base 0x00f60023, .STORE (0,r 15,r 12,1), .STORE (0,r 15,r 12,1)⟩,
   ⟨108, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨112, .base 0x00775713, .SHIFTIOP (7,r 14,r 14,.SRLI), .SHIFTIOP (7,r 14,r 14,.SRLI)⟩,
   ⟨116, .base 0xfedff06f, .JAL (-20,r 0), .JAL (-20,r 0)⟩,
   ⟨120, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨124, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨128, .base 0x0185b703, .LOAD (24,r 11,r 14,false,8), .LOAD (24,r 11,r 14,false,8)⟩,
   ⟨132, .base 0x00371713, .SHIFTIOP (3,r 14,r 14,.SLLI), .SHIFTIOP (3,r 14,r 14,.SLLI)⟩,
   ⟨136, .base 0x00270713, .ITYPE (2,r 14,r 14,.ADDI), .ITYPE (2,r 14,r 14,.ADDI)⟩,
   ⟨140, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨144, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨148, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨152, .base 0x01076c63, .BTYPE (24,r 16,r 14,.BLTU), .BTYPE (24,r 16,r 14,.BLTU)⟩,
   ⟨156, .base 0x08076793, .ITYPE (128,r 14,r 15,.ORI), .ITYPE (128,r 14,r 15,.ORI)⟩,
   ⟨160, .base 0x00f60023, .STORE (0,r 15,r 12,1), .STORE (0,r 15,r 12,1)⟩,
   ⟨164, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨168, .base 0x00775713, .SHIFTIOP (7,r 14,r 14,.SRLI), .SHIFTIOP (7,r 14,r 14,.SRLI)⟩,
   ⟨172, .base 0xfedff06f, .JAL (-20,r 0), .JAL (-20,r 0)⟩,
   ⟨176, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨180, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨184, .base 0x40d60633, .RTYPE (r 13,r 12,r 12,.SUB), .RTYPE (r 13,r 12,r 12,.SUB)⟩,
   ⟨188, .base 0x00c5b423, .STORE (8,r 12,r 11,8), .STORE (8,r 12,r 11,8)⟩,
   ⟨192, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨196, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨200, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨204, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 208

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
  | .Regidx 14 => s.regs.get? .x14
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

def siteAt (index : Fin 52) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 52) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 52) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 52) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 52) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.GSRpc.RISCV64
