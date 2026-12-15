import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnConnected

noncomputable section

namespace Libp2p.OnConnected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

private def multiply : instruction :=
  .MUL (r 16, r 15, r 15,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

def sites : List Site :=
  [⟨0, .base 0x01063703, .LOAD (16,r 12,r 14,false,8), .LOAD (16,r 12,r 14,false,8)⟩,
   ⟨4, .base 0x02071793, .SHIFTIOP (32,r 14,r 15,.SLLI), .SHIFTIOP (32,r 14,r 15,.SLLI)⟩,
   ⟨8, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨12, .base 0x51853803, .LOAD (1304,r 10,r 16,false,8), .LOAD (1304,r 10,r 16,false,8)⟩,
   ⟨16, .base 0x0907fe63, .BTYPE (156,r 16,r 15,.BGEU), .BTYPE (156,r 16,r 15,.BGEU)⟩,
   ⟨20, .base 0x69000813, .ITYPE (1680,r 0,r 16,.ADDI), .ITYPE (1680,r 0,r 16,.ADDI)⟩,
   ⟨24, .base 0x030787b3, multiply, multiply⟩,
   ⟨28, .base 0x51053803, .LOAD (1296,r 10,r 16,false,8), .LOAD (1296,r 10,r 16,false,8)⟩,
   ⟨32, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨36, .base 0x00f50533, .RTYPE (r 15,r 10,r 10,.ADD), .RTYPE (r 15,r 10,r 10,.ADD)⟩,
   ⟨40, .base 0x00053803, .LOAD (0,r 10,r 16,false,8), .LOAD (0,r 10,r 16,false,8)⟩,
   ⟨44, .base 0x02075713, .SHIFTIOP (32,r 14,r 14,.SRLI), .SHIFTIOP (32,r 14,r 14,.SRLI)⟩,
   ⟨48, .base 0x00100693, .ITYPE (1,r 0,r 13,.ADDI), .ITYPE (1,r 0,r 13,.ADDI)⟩,
   ⟨52, .base 0x02069693, .SHIFTIOP (32,r 13,r 13,.SLLI), .SHIFTIOP (32,r 13,r 13,.SLLI)⟩,
   ⟨56, .base 0x00d76733, .RTYPE (r 13,r 14,r 14,.OR), .RTYPE (r 13,r 14,r 14,.OR)⟩,
   ⟨60, .base 0x06e81863, .BTYPE (112,r 14,r 16,.BNE), .BTYPE (112,r 14,r 16,.BNE)⟩,
   ⟨64, .base 0x00853883, .LOAD (8,r 10,r 17,false,8), .LOAD (8,r 10,r 17,false,8)⟩,
   ⟨68, .base 0x4008f713, .ITYPE (1024,r 17,r 14,.ANDI), .ITYPE (1024,r 17,r 14,.ANDI)⟩,
   ⟨72, .base 0x06071263, .BTYPE (100,r 0,r 14,.BNE), .BTYPE (100,r 0,r 14,.BNE)⟩,
   ⟨76, .base 0x09853783, .LOAD (152,r 10,r 15,false,8), .LOAD (152,r 10,r 15,false,8)⟩,
   ⟨80, .base 0x2e400713, .ITYPE (740,r 0,r 14,.ADDI), .ITYPE (740,r 0,r 14,.ADDI)⟩,
   ⟨84, .base 0x04f76863, .BTYPE (80,r 15,r 14,.BLTU), .BTYPE (80,r 15,r 14,.BLTU)⟩,
   ⟨88, .base 0x00d686b3, .RTYPE (r 13,r 13,r 13,.ADD), .RTYPE (r 13,r 13,r 13,.ADD)⟩,
   ⟨92, .base 0x00d86833, .RTYPE (r 13,r 16,r 16,.OR), .RTYPE (r 13,r 16,r 16,.OR)⟩,
   ⟨96, .base 0x01053023, .STORE (0,r 16,r 10,8), .STORE (0,r 16,r 10,8)⟩,
   ⟨100, .base 0x0108e893, .ITYPE (16,r 17,r 17,.ORI), .ITYPE (16,r 17,r 17,.ORI)⟩,
   ⟨104, .base 0x01153423, .STORE (8,r 17,r 10,8), .STORE (8,r 17,r 10,8)⟩,
   ⟨108, .base 0x01c78893, .ITYPE (28,r 15,r 17,.ADDI), .ITYPE (28,r 15,r 17,.ADDI)⟩,
   ⟨112, .base 0x09153c23, .STORE (152,r 17,r 10,8), .STORE (152,r 17,r 10,8)⟩,
   ⟨116, .base 0x65153c23, .STORE (1624,r 17,r 10,8), .STORE (1624,r 17,r 10,8)⟩,
   ⟨120, .base 0x0a050713, .ITYPE (160,r 10,r 14,.ADDI), .ITYPE (160,r 10,r 14,.ADDI)⟩,
   ⟨124, .base 0x00f707b3, .RTYPE (r 15,r 14,r 15,.ADD), .RTYPE (r 15,r 14,r 15,.ADD)⟩,
   ⟨128, .base 0x01c00693, .ITYPE (28,r 0,r 13,.ADDI), .ITYPE (28,r 0,r 13,.ADDI)⟩,
   ⟨132, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨136, .base 0x02d60263, .BTYPE (36,r 13,r 12,.BEQ), .BTYPE (36,r 13,r 12,.BEQ)⟩,
   ⟨140, .base 0x00c588b3, .RTYPE (r 12,r 11,r 17,.ADD), .RTYPE (r 12,r 11,r 17,.ADD)⟩,
   ⟨144, .base 0x0008c883, .LOAD (0,r 17,r 17,true,1), .LOAD (0,r 17,r 17,true,1)⟩,
   ⟨148, .base 0x00c78833, .RTYPE (r 12,r 15,r 16,.ADD), .RTYPE (r 12,r 15,r 16,.ADD)⟩,
   ⟨152, .base 0x01180023, .STORE (0,r 17,r 16,1), .STORE (0,r 17,r 16,1)⟩,
   ⟨156, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨160, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨164, .base 0x00100513, .ITYPE (1,r 0,r 10,.ADDI), .ITYPE (1,r 0,r 10,.ADDI)⟩,
   ⟨168, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨172, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨176, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 180

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 12 => s.regs.get? .x12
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

def siteAt (index : Fin 45) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 45) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 45) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 45) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 45) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.OnConnected.RISCV64
