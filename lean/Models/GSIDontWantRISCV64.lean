import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GSIDontWant

noncomputable section

namespace Libp2p.GSIDontWant.RISCV64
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
   ⟨16, .base 0x49053783, .LOAD (1168,r 10,r 15,false,8), .LOAD (1168,r 10,r 15,false,8)⟩,
   ⟨20, .base 0x0a078e63, .BTYPE (188,r 0,r 15,.BEQ), .BTYPE (188,r 0,r 15,.BEQ)⟩,
   ⟨24, .base 0x0005b803, .LOAD (0,r 11,r 16,false,8), .LOAD (0,r 11,r 16,false,8)⟩,
   ⟨28, .base 0x0af86a63, .BTYPE (180,r 15,r 16,.BLTU), .BTYPE (180,r 15,r 16,.BLTU)⟩,
   ⟨32, .base 0x53853603, .LOAD (1336,r 10,r 12,false,8), .LOAD (1336,r 10,r 12,false,8)⟩,
   ⟨36, .base 0x53053683, .LOAD (1328,r 10,r 13,false,8), .LOAD (1328,r 10,r 13,false,8)⟩,
   ⟨40, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨44, .base 0x0a060263, .BTYPE (164,r 0,r 12,.BEQ), .BTYPE (164,r 0,r 12,.BEQ)⟩,
   ⟨48, .base 0x0085b783, .LOAD (8,r 11,r 15,false,8), .LOAD (8,r 11,r 15,false,8)⟩,
   ⟨52, .base 0x08f68463, .BTYPE (136,r 15,r 13,.BEQ), .BTYPE (136,r 15,r 13,.BEQ)⟩,
   ⟨56, .base 0x00d50833, .RTYPE (r 13,r 10,r 16,.ADD), .RTYPE (r 13,r 10,r 16,.ADD)⟩,
   ⟨60, .base 0x00083783, .LOAD (0,r 16,r 15,false,8), .LOAD (0,r 16,r 15,false,8)⟩,
   ⟨64, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨68, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨72, .base 0x06579a63, .BTYPE (116,r 5,r 15,.BNE), .BTYPE (116,r 5,r 15,.BNE)⟩,
   ⟨76, .base 0x04883883, .LOAD (72,r 16,r 17,false,8), .LOAD (72,r 16,r 17,false,8)⟩,
   ⟨80, .base 0x00a8f793, .ITYPE (10,r 17,r 15,.ANDI), .ITYPE (10,r 17,r 15,.ANDI)⟩,
   ⟨84, .base 0x00a00293, .ITYPE (10,r 0,r 5,.ADDI), .ITYPE (10,r 0,r 5,.ADDI)⟩,
   ⟨88, .base 0x06579263, .BTYPE (100,r 5,r 15,.BNE), .BTYPE (100,r 5,r 15,.BNE)⟩,
   ⟨92, .base 0x05083783, .LOAD (80,r 16,r 15,false,8), .LOAD (80,r 16,r 15,false,8)⟩,
   ⟨96, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨100, .base 0x04078c63, .BTYPE (88,r 0,r 15,.BEQ), .BTYPE (88,r 0,r 15,.BEQ)⟩,
   ⟨104, .base 0x00e50833, .RTYPE (r 14,r 10,r 16,.ADD), .RTYPE (r 14,r 10,r 16,.ADD)⟩,
   ⟨108, .base 0x00083803, .LOAD (0,r 16,r 16,false,8), .LOAD (0,r 16,r 16,false,8)⟩,
   ⟨112, .base 0x00387793, .ITYPE (3,r 16,r 15,.ANDI), .ITYPE (3,r 16,r 15,.ANDI)⟩,
   ⟨116, .base 0x00300293, .ITYPE (3,r 0,r 5,.ADDI), .ITYPE (3,r 0,r 5,.ADDI)⟩,
   ⟨120, .base 0x04579263, .BTYPE (68,r 5,r 15,.BNE), .BTYPE (68,r 5,r 15,.BNE)⟩,
   ⟨124, .base 0x0028d893, .SHIFTIOP (2,r 17,r 17,.SRLI), .SHIFTIOP (2,r 17,r 17,.SRLI)⟩,
   ⟨128, .base 0x011877b3, .RTYPE (r 17,r 16,r 15,.AND), .RTYPE (r 17,r 16,r 15,.AND)⟩,
   ⟨132, .base 0x0205b803, .LOAD (32,r 11,r 16,false,8), .LOAD (32,r 11,r 16,false,8)⟩,
   ⟨136, .base 0x0107f7b3, .RTYPE (r 16,r 15,r 15,.AND), .RTYPE (r 16,r 15,r 15,.AND)⟩,
   ⟨140, .base 0x02079863, .BTYPE (48,r 0,r 15,.BNE), .BTYPE (48,r 0,r 15,.BNE)⟩,
   ⟨144, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨148, .base 0x02d13423, .STORE (40,r 13,r 2,8), .STORE (40,r 13,r 2,8)⟩,
   ⟨152, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨156, .base 0x03058593, .ITYPE (48,r 11,r 11,.ADDI), .ITYPE (48,r 11,r 11,.ADDI)⟩,
   ⟨160, .base 0x02d5b423, .STORE (40,r 13,r 11,8), .STORE (40,r 13,r 11,8)⟩,
   ⟨164, .base 0xa2cf30ef, .JAL (2044460,r 1), .JAL (2044460,r 1)⟩,
   ⟨168, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨172, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨176, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨180, .base 0x02813683, .LOAD (40,r 2,r 13,false,8), .LOAD (40,r 2,r 13,false,8)⟩,
   ⟨184, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨188, .base 0x0185b783, .LOAD (24,r 11,r 15,false,8), .LOAD (24,r 11,r 15,false,8)⟩,
   ⟨192, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨196, .base 0x0b868693, .ITYPE (184,r 13,r 13,.ADDI), .ITYPE (184,r 13,r 13,.ADDI)⟩,
   ⟨200, .base 0xfff60613, .ITYPE (4095,r 12,r 12,.ADDI), .ITYPE (4095,r 12,r 12,.ADDI)⟩,
   ⟨204, .base 0xf61ff06f, .JAL (2096992,r 0), .JAL (2096992,r 0)⟩,
   ⟨208, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨212, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨216, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨220, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 224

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
  | .Regidx 15 => s.regs.get? .x15
  | .Regidx 16 => s.regs.get? .x16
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

def siteAt (index : Fin 56) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 56) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 56) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 56) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 56) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.GSIDontWant.RISCV64
