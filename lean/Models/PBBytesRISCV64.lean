import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.PBBytes

noncomputable section

namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x01053703, .LOAD (16,r 10,r 14,false,8), .LOAD (16,r 10,r 14,false,8)⟩,
   ⟨4, .base 0x00e585b3, .RTYPE (r 14,r 11,r 11,.ADD), .RTYPE (r 14,r 11,r 11,.ADD)⟩,
   ⟨8, .base 0x01853703, .LOAD (24,r 10,r 14,false,8), .LOAD (24,r 10,r 14,false,8)⟩,
   ⟨12, .base 0x00e60633, .RTYPE (r 14,r 12,r 12,.ADD), .RTYPE (r 14,r 12,r 12,.ADD)⟩,
   ⟨16, .base 0x00060713, .ITYPE (0,r 12,r 14,.ADDI), .ITYPE (0,r 12,r 14,.ADDI)⟩,
   ⟨20, .base 0x00053783, .LOAD (0,r 10,r 15,false,8), .LOAD (0,r 10,r 15,false,8)⟩,
   ⟨24, .base 0x00379793, .SHIFTIOP (3,r 15,r 15,.SLLI), .SHIFTIOP (3,r 15,r 15,.SLLI)⟩,
   ⟨28, .base 0x00278793, .ITYPE (2,r 15,r 15,.ADDI), .ITYPE (2,r 15,r 15,.ADDI)⟩,
   ⟨32, .base 0x08000893, .ITYPE (128,r 0,r 17,.ADDI), .ITYPE (128,r 0,r 17,.ADDI)⟩,
   ⟨36, .base 0x0117ec63, .BTYPE (24,r 17,r 15,.BLTU), .BTYPE (24,r 17,r 15,.BLTU)⟩,
   ⟨40, .base 0x0807e813, .ITYPE (128,r 15,r 16,.ORI), .ITYPE (128,r 15,r 16,.ORI)⟩,
   ⟨44, .base 0x01070023, .STORE (0,r 16,r 14,1), .STORE (0,r 16,r 14,1)⟩,
   ⟨48, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨52, .base 0x0077d793, .SHIFTIOP (7,r 15,r 15,.SRLI), .SHIFTIOP (7,r 15,r 15,.SRLI)⟩,
   ⟨56, .base 0xfedff06f, .JAL (-20,r 0), .JAL (-20,r 0)⟩,
   ⟨60, .base 0x00f70023, .STORE (0,r 15,r 14,1), .STORE (0,r 15,r 14,1)⟩,
   ⟨64, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨68, .base 0x00853783, .LOAD (8,r 10,r 15,false,8), .LOAD (8,r 10,r 15,false,8)⟩,
   ⟨72, .base 0x0117ec63, .BTYPE (24,r 17,r 15,.BLTU), .BTYPE (24,r 17,r 15,.BLTU)⟩,
   ⟨76, .base 0x0807e813, .ITYPE (128,r 15,r 16,.ORI), .ITYPE (128,r 15,r 16,.ORI)⟩,
   ⟨80, .base 0x01070023, .STORE (0,r 16,r 14,1), .STORE (0,r 16,r 14,1)⟩,
   ⟨84, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨88, .base 0x0077d793, .SHIFTIOP (7,r 15,r 15,.SRLI), .SHIFTIOP (7,r 15,r 15,.SRLI)⟩,
   ⟨92, .base 0xfedff06f, .JAL (-20,r 0), .JAL (-20,r 0)⟩,
   ⟨96, .base 0x00f70023, .STORE (0,r 15,r 14,1), .STORE (0,r 15,r 14,1)⟩,
   ⟨100, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨104, .base 0x00853783, .LOAD (8,r 10,r 15,false,8), .LOAD (8,r 10,r 15,false,8)⟩,
   ⟨108, .base 0x00078e63, .BTYPE (28,r 0,r 15,.BEQ), .BTYPE (28,r 0,r 15,.BEQ)⟩,
   ⟨112, .base 0x0005c803, .LOAD (0,r 11,r 16,true,1), .LOAD (0,r 11,r 16,true,1)⟩,
   ⟨116, .base 0x01070023, .STORE (0,r 16,r 14,1), .STORE (0,r 16,r 14,1)⟩,
   ⟨120, .base 0x00158593, .ITYPE (1,r 11,r 11,.ADDI), .ITYPE (1,r 11,r 11,.ADDI)⟩,
   ⟨124, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨128, .base 0xfff78793, .ITYPE (-1,r 15,r 15,.ADDI), .ITYPE (-1,r 15,r 15,.ADDI)⟩,
   ⟨132, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨136, .base 0x40c70733, .RTYPE (r 12,r 14,r 14,.SUB), .RTYPE (r 12,r 14,r 14,.SUB)⟩,
   ⟨140, .base 0x00e6b023, .STORE (0,r 14,r 13,8), .STORE (0,r 14,r 13,8)⟩,
   ⟨144, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨148, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 152

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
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

def siteAt (index : Fin 38) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 38) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 38) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 38) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 38) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.PBBytes.RISCV64
