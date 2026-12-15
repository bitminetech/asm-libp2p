import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ConnOut

noncomputable section

namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf5010113, .ITYPE (-176,r 2,r 2,.ADDI), .ITYPE (-176,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00060513, .ITYPE (0,r 12,r 10,.ADDI), .ITYPE (0,r 12,r 10,.ADDI)⟩,
   ⟨16, .base 0x02010613, .ITYPE (32,r 2,r 12,.ADDI), .ITYPE (32,r 2,r 12,.ADDI)⟩,
   ⟨20, .base 0xb5dff0ef, .JAL (-1188,r 1), .JAL (-1188,r 1)⟩,
   ⟨24, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨28, .base 0x02010593, .ITYPE (32,r 2,r 11,.ADDI), .ITYPE (32,r 2,r 11,.ADDI)⟩,
   ⟨32, .base 0x01810613, .ITYPE (24,r 2,r 12,.ADDI), .ITYPE (24,r 2,r 12,.ADDI)⟩,
   ⟨36, .base 0xa2dfd0ef, .JAL (-9684,r 1), .JAL (-9684,r 1)⟩,
   ⟨40, .base 0x02051e63, .BTYPE (60,r 0,r 10,.BNE), .BTYPE (60,r 0,r 10,.BNE)⟩,
   ⟨44, .base 0x01013703, .LOAD (16,r 2,r 14,false,8), .LOAD (16,r 2,r 14,false,8)⟩,
   ⟨48, .base 0x01813783, .LOAD (24,r 2,r 15,false,8), .LOAD (24,r 2,r 15,false,8)⟩,
   ⟨52, .base 0x0a070713, .ITYPE (160,r 14,r 14,.ADDI), .ITYPE (160,r 14,r 14,.ADDI)⟩,
   ⟨56, .base 0x00f707b3, .RTYPE (r 15,r 14,r 15,.ADD), .RTYPE (r 15,r 14,r 15,.ADD)⟩,
   ⟨60, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨64, .base 0x02013683, .LOAD (32,r 2,r 13,false,8), .LOAD (32,r 2,r 13,false,8)⟩,
   ⟨68, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨72, .base 0x00d60e63, .BTYPE (28,r 13,r 12,.BEQ), .BTYPE (28,r 13,r 12,.BEQ)⟩,
   ⟨76, .base 0x00c588b3, .RTYPE (r 12,r 11,r 17,.ADD), .RTYPE (r 12,r 11,r 17,.ADD)⟩,
   ⟨80, .base 0x0008c883, .LOAD (0,r 17,r 17,true,1), .LOAD (0,r 17,r 17,true,1)⟩,
   ⟨84, .base 0x00c78833, .RTYPE (r 12,r 15,r 16,.ADD), .RTYPE (r 12,r 15,r 16,.ADD)⟩,
   ⟨88, .base 0x01180023, .STORE (0,r 17,r 16,1), .STORE (0,r 17,r 16,1)⟩,
   ⟨92, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨96, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨100, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨104, .base 0x0b010113, .ITYPE (176,r 2,r 2,.ADDI), .ITYPE (176,r 2,r 2,.ADDI)⟩,
   ⟨108, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 112

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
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

def siteAt (index : Fin 28) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 28) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 28) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 28) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 28) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ConnOut.RISCV64
