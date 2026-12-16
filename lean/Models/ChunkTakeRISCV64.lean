import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ChunkTake

noncomputable section

namespace Libp2p.ChunkTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xff010113, .ITYPE (-16,r 2,r 2,.ADDI), .ITYPE (-16,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨12, .base 0x00d50733, .RTYPE (r 13,r 10,r 14,.ADD), .RTYPE (r 13,r 10,r 14,.ADD)⟩,
   ⟨16, .base 0x00873783, .LOAD (8,r 14,r 15,false,8), .LOAD (8,r 14,r 15,false,8)⟩,
   ⟨20, .base 0x01073803, .LOAD (16,r 14,r 16,false,8), .LOAD (16,r 14,r 16,false,8)⟩,
   ⟨24, .base 0x410788b3, .RTYPE (r 16,r 15,r 17,.SUB), .RTYPE (r 16,r 15,r 17,.SUB)⟩,
   ⟨28, .base 0x0085b283, .LOAD (8,r 11,r 5,false,8), .LOAD (8,r 11,r 5,false,8)⟩,
   ⟨32, .base 0x0058e463, .BTYPE (8,r 5,r 17,.BLTU), .BTYPE (8,r 5,r 17,.BLTU)⟩,
   ⟨36, .base 0x00028893, .ITYPE (0,r 5,r 17,.ADDI), .ITYPE (0,r 5,r 17,.ADDI)⟩,
   ⟨40, .base 0x0185b283, .LOAD (24,r 11,r 5,false,8), .LOAD (24,r 11,r 5,false,8)⟩,
   ⟨44, .base 0x00560633, .RTYPE (r 5,r 12,r 12,.ADD), .RTYPE (r 5,r 12,r 12,.ADD)⟩,
   ⟨48, .base 0x01870693, .ITYPE (24,r 14,r 13,.ADDI), .ITYPE (24,r 14,r 13,.ADDI)⟩,
   ⟨52, .base 0x010686b3, .RTYPE (r 16,r 13,r 13,.ADD), .RTYPE (r 16,r 13,r 13,.ADD)⟩,
   ⟨56, .base 0x00088293, .ITYPE (0,r 17,r 5,.ADDI), .ITYPE (0,r 17,r 5,.ADDI)⟩,
   ⟨60, .base 0x00028e63, .BTYPE (28,r 0,r 5,.BEQ), .BTYPE (28,r 0,r 5,.BEQ)⟩,
   ⟨64, .base 0x0006c303, .LOAD (0,r 13,r 6,true,1), .LOAD (0,r 13,r 6,true,1)⟩,
   ⟨68, .base 0x00660023, .STORE (0,r 6,r 12,1), .STORE (0,r 6,r 12,1)⟩,
   ⟨72, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨76, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨80, .base 0xfff28293, .ITYPE (-1,r 5,r 5,.ADDI), .ITYPE (-1,r 5,r 5,.ADDI)⟩,
   ⟨84, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨88, .base 0x0105b603, .LOAD (16,r 11,r 12,false,8), .LOAD (16,r 11,r 12,false,8)⟩,
   ⟨92, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨96, .base 0x06863683, .LOAD (104,r 12,r 13,false,8), .LOAD (104,r 12,r 13,false,8)⟩,
   ⟨100, .base 0x411686b3, .RTYPE (r 17,r 13,r 13,.SUB), .RTYPE (r 17,r 13,r 13,.SUB)⟩,
   ⟨104, .base 0x01180833, .RTYPE (r 17,r 16,r 16,.ADD), .RTYPE (r 17,r 16,r 16,.ADD)⟩,
   ⟨108, .base 0x0115b423, .STORE (8,r 17,r 11,8), .STORE (8,r 17,r 11,8)⟩,
   ⟨112, .base 0x01073823, .STORE (16,r 16,r 14,8), .STORE (16,r 16,r 14,8)⟩,
   ⟨116, .base 0x06d63423, .STORE (104,r 13,r 12,8), .STORE (104,r 13,r 12,8)⟩,
   ⟨120, .base 0x00f80663, .BTYPE (12,r 15,r 16,.BEQ), .BTYPE (12,r 15,r 16,.BEQ)⟩,
   ⟨124, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨128, .base 0x01c0006f, .JAL (28,r 0), .JAL (28,r 0)⟩,
   ⟨132, .base 0x00073683, .LOAD (0,r 14,r 13,false,8), .LOAD (0,r 14,r 13,false,8)⟩,
   ⟨136, .base 0x04d63c23, .STORE (88,r 13,r 12,8), .STORE (88,r 13,r 12,8)⟩,
   ⟨140, .base 0xfff00293, .ITYPE (-1,r 0,r 5,.ADDI), .ITYPE (-1,r 0,r 5,.ADDI)⟩,
   ⟨144, .base 0x00569463, .BTYPE (8,r 5,r 13,.BNE), .BTYPE (8,r 5,r 13,.BNE)⟩,
   ⟨148, .base 0x06d63023, .STORE (96,r 13,r 12,8), .STORE (96,r 13,r 12,8)⟩,
   ⟨152, .base 0xf88f80ef, .JAL (-30840,r 1), .JAL (-30840,r 1)⟩,
   ⟨156, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨160, .base 0x01010113, .ITYPE (16,r 2,r 2,.ADDI), .ITYPE (16,r 2,r 2,.ADDI)⟩,
   ⟨164, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 168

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

def siteAt (index : Fin 42) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 42) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 42) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 42) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 42) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ChunkTake.RISCV64
