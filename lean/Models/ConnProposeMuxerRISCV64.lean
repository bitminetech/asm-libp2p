import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ConnProposeMuxer

noncomputable section

namespace Libp2p.ConnProposeMuxer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x09853783, .LOAD (152,r 10,r 15,false,8), .LOAD (152,r 10,r 15,false,8)⟩,
   ⟨4, .base 0x2de00693, .ITYPE (734,r 0,r 13,.ADDI), .ITYPE (734,r 0,r 13,.ADDI)⟩,
   ⟨8, .base 0x06f6e063, .BTYPE (96,r 15,r 13,.BLTU), .BTYPE (96,r 15,r 13,.BLTU)⟩,
   ⟨12, .base 0x00853803, .LOAD (8,r 10,r 16,false,8), .LOAD (8,r 10,r 16,false,8)⟩,
   ⟨16, .base 0x01086813, .ITYPE (16,r 16,r 16,.ORI), .ITYPE (16,r 16,r 16,.ORI)⟩,
   ⟨20, .base 0x00063883, .LOAD (0,r 12,r 17,false,8), .LOAD (0,r 12,r 17,false,8)⟩,
   ⟨24, .base 0x0018f893, .ITYPE (1,r 17,r 17,.ANDI), .ITYPE (1,r 17,r 17,.ANDI)⟩,
   ⟨28, .base 0x00089463, .BTYPE (8,r 0,r 17,.BNE), .BTYPE (8,r 0,r 17,.BNE)⟩,
   ⟨32, .base 0x08086813, .ITYPE (128,r 16,r 16,.ORI), .ITYPE (128,r 16,r 16,.ORI)⟩,
   ⟨36, .base 0x08087893, .ITYPE (128,r 16,r 17,.ANDI), .ITYPE (128,r 16,r 17,.ANDI)⟩,
   ⟨40, .base 0x00088463, .BTYPE (8,r 0,r 17,.BEQ), .BTYPE (8,r 0,r 17,.BEQ)⟩,
   ⟨44, .base 0x02858593, .ITYPE (40,r 11,r 11,.ADDI), .ITYPE (40,r 11,r 11,.ADDI)⟩,
   ⟨48, .base 0x01053423, .STORE (8,r 16,r 10,8), .STORE (8,r 16,r 10,8)⟩,
   ⟨52, .base 0x02278893, .ITYPE (34,r 15,r 17,.ADDI), .ITYPE (34,r 15,r 17,.ADDI)⟩,
   ⟨56, .base 0x09153c23, .STORE (152,r 17,r 10,8), .STORE (152,r 17,r 10,8)⟩,
   ⟨60, .base 0x0a050713, .ITYPE (160,r 10,r 14,.ADDI), .ITYPE (160,r 10,r 14,.ADDI)⟩,
   ⟨64, .base 0x00f707b3, .RTYPE (r 15,r 14,r 15,.ADD), .RTYPE (r 15,r 14,r 15,.ADD)⟩,
   ⟨68, .base 0x02200693, .ITYPE (34,r 0,r 13,.ADDI), .ITYPE (34,r 0,r 13,.ADDI)⟩,
   ⟨72, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨76, .base 0x02d60263, .BTYPE (36,r 13,r 12,.BEQ), .BTYPE (36,r 13,r 12,.BEQ)⟩,
   ⟨80, .base 0x00c588b3, .RTYPE (r 12,r 11,r 17,.ADD), .RTYPE (r 12,r 11,r 17,.ADD)⟩,
   ⟨84, .base 0x0008c883, .LOAD (0,r 17,r 17,true,1), .LOAD (0,r 17,r 17,true,1)⟩,
   ⟨88, .base 0x00c78833, .RTYPE (r 12,r 15,r 16,.ADD), .RTYPE (r 12,r 15,r 16,.ADD)⟩,
   ⟨92, .base 0x01180023, .STORE (0,r 17,r 16,1), .STORE (0,r 17,r 16,1)⟩,
   ⟨96, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨100, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨104, .base 0x00100513, .ITYPE (1,r 0,r 10,.ADDI), .ITYPE (1,r 0,r 10,.ADDI)⟩,
   ⟨108, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨112, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨116, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 120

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

def siteAt (index : Fin 30) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 30) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 30) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 30) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 30) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ConnProposeMuxer.RISCV64
