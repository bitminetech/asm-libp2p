import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ConnClose

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfc010113, .ITYPE (4032,r 2,r 2,.ADDI), .ITYPE (4032,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨16, .base 0x02d13023, .STORE (32,r 13,r 2,8), .STORE (32,r 13,r 2,8)⟩,
   ⟨20, .base 0x02b13c23, .STORE (56,r 11,r 2,8), .STORE (56,r 11,r 2,8)⟩,
   ⟨24, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨28, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨32, .base 0x00073783, .LOAD (0,r 14,r 15,false,8), .LOAD (0,r 14,r 15,false,8)⟩,
   ⟨36, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨40, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨44, .base 0x00600293, .ITYPE (6,r 0,r 5,.ADDI), .ITYPE (6,r 0,r 5,.ADDI)⟩,
   ⟨48, .base 0x0457fe63, .BTYPE (92,r 5,r 15,.BGEU), .BTYPE (92,r 5,r 15,.BGEU)⟩,
   ⟨52, .base 0x25d0f0ef, .JAL (64092,r 1), .JAL (64092,r 1)⟩,
   ⟨56, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨60, .base 0x03813583, .LOAD (56,r 2,r 11,false,8), .LOAD (56,r 2,r 11,false,8)⟩,
   ⟨64, .base 0x00858593, .ITYPE (8,r 11,r 11,.ADDI), .ITYPE (8,r 11,r 11,.ADDI)⟩,
   ⟨68, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨72, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨76, .base 0x00073783, .LOAD (0,r 14,r 15,false,8), .LOAD (0,r 14,r 15,false,8)⟩,
   ⟨80, .base 0x02079793, .SHIFTIOP (32,r 15,r 15,.SLLI), .SHIFTIOP (32,r 15,r 15,.SLLI)⟩,
   ⟨84, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨88, .base 0x00700813, .ITYPE (7,r 0,r 16,.ADDI), .ITYPE (7,r 0,r 16,.ADDI)⟩,
   ⟨92, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨96, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨100, .base 0x00f73023, .STORE (0,r 15,r 14,8), .STORE (0,r 15,r 14,8)⟩,
   ⟨104, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨108, .base 0xd25ff0ef, .JAL (2096420,r 1), .JAL (2096420,r 1)⟩,
   ⟨112, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨116, .base 0x03813583, .LOAD (56,r 2,r 11,false,8), .LOAD (56,r 2,r 11,false,8)⟩,
   ⟨120, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨124, .base 0x00e50533, .RTYPE (r 14,r 10,r 10,.ADD), .RTYPE (r 14,r 10,r 10,.ADD)⟩,
   ⟨128, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨132, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨136, .base 0x018000ef, .JAL (24,r 1), .JAL (24,r 1)⟩,
   ⟨140, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨144, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨148, .base 0x04010113, .ITYPE (64,r 2,r 2,.ADDI), .ITYPE (64,r 2,r 2,.ADDI)⟩,
   ⟨152, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xfc010113,0x00113423,0x00a13823,0x00c13c23,0x02d13023,0x02b13c23,0x0085b703,0x00a70733,0x00073783,0x0207d793,0xfff78793,0x00600293,0x0457fe63,0x25d0f0ef,0x01013503,0x03813583,0x00858593,0x0005b703,0x00a70733,0x00073783,0x02079793,0x0207d793,0x00700813,0x02081813,0x010787b3,0x00f73023,0x03010613,0xd25ff0ef,0x01013503,0x03813583,0x0085b703,0x00e50533,0x01813583,0x03010613,0x018000ef,0x00000513,0x00813083,0x04010113,0x00008067]

def image : List (BitVec 8) :=
  words.flatMap (fun w => (YamuxHeader.RISCV64.Encoding.base w).bytes)

theorem imagePartition : sites.flatMap (·.encoding.bytes) = image := by
  decide +kernel

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .CSRReg (1, source, .Regidx 0, .CSRRS) => Libp2p.RISCV64.FFlags.csrSetFFlags source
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
  | .Regidx 5 => s.regs.get? .x5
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

end Libp2p.ConnClose.RISCV64
