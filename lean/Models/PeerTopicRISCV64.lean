import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.PeerTopic

noncomputable section

namespace Libp2p.PeerTopic.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0105b683, .LOAD (16,r 11,r 13,false,8), .LOAD (16,r 11,r 13,false,8)⟩,
   ⟨4, .base 0x02f68713, .ITYPE (47,r 13,r 14,.ADDI), .ITYPE (47,r 13,r 14,.ADDI)⟩,
   ⟨8, .base 0xff877713, .ITYPE (-8,r 14,r 14,.ANDI), .ITYPE (-8,r 14,r 14,.ANDI)⟩,
   ⟨12, .base 0x00853783, .LOAD (8,r 10,r 15,false,8), .LOAD (8,r 10,r 15,false,8)⟩,
   ⟨16, .base 0x01053803, .LOAD (16,r 10,r 16,false,8), .LOAD (16,r 10,r 16,false,8)⟩,
   ⟨20, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨24, .base 0x00053883, .LOAD (0,r 10,r 17,false,8), .LOAD (0,r 10,r 17,false,8)⟩,
   ⟨28, .base 0x40f888b3, .RTYPE (r 15,r 17,r 17,.SUB), .RTYPE (r 15,r 17,r 17,.SUB)⟩,
   ⟨32, .base 0x06e8e463, .BTYPE (104,r 14,r 17,.BLTU), .BTYPE (104,r 14,r 17,.BLTU)⟩,
   ⟨36, .base 0x00f507b3, .RTYPE (r 15,r 10,r 15,.ADD), .RTYPE (r 15,r 10,r 15,.ADD)⟩,
   ⟨40, .base 0x00063883, .LOAD (0,r 12,r 17,false,8), .LOAD (0,r 12,r 17,false,8)⟩,
   ⟨44, .base 0x00863283, .LOAD (8,r 12,r 5,false,8), .LOAD (8,r 12,r 5,false,8)⟩,
   ⟨48, .base 0x00e80833, .RTYPE (r 14,r 16,r 16,.ADD), .RTYPE (r 14,r 16,r 16,.ADD)⟩,
   ⟨52, .base 0x01053823, .STORE (16,r 16,r 10,8), .STORE (16,r 16,r 10,8)⟩,
   ⟨56, .base 0x00e7b023, .STORE (0,r 14,r 15,8), .STORE (0,r 14,r 15,8)⟩,
   ⟨60, .base 0x01300813, .ITYPE (19,r 0,r 16,.ADDI), .ITYPE (19,r 0,r 16,.ADDI)⟩,
   ⟨64, .base 0x0107b423, .STORE (8,r 16,r 15,8), .STORE (8,r 16,r 15,8)⟩,
   ⟨68, .base 0x0117b823, .STORE (16,r 17,r 15,8), .STORE (16,r 17,r 15,8)⟩,
   ⟨72, .base 0x0057bc23, .STORE (24,r 5,r 15,8), .STORE (24,r 5,r 15,8)⟩,
   ⟨76, .base 0x00e78833, .RTYPE (r 14,r 15,r 16,.ADD), .RTYPE (r 14,r 15,r 16,.ADD)⟩,
   ⟨80, .base 0xfe083c23, .STORE (-8,r 0,r 16,8), .STORE (-8,r 0,r 16,8)⟩,
   ⟨84, .base 0x02d7b023, .STORE (32,r 13,r 15,8), .STORE (32,r 13,r 15,8)⟩,
   ⟨88, .base 0x02058593, .ITYPE (32,r 11,r 11,.ADDI), .ITYPE (32,r 11,r 11,.ADDI)⟩,
   ⟨92, .base 0x02878793, .ITYPE (40,r 15,r 15,.ADDI), .ITYPE (40,r 15,r 15,.ADDI)⟩,
   ⟨96, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨100, .base 0x00d60e63, .BTYPE (28,r 13,r 12,.BEQ), .BTYPE (28,r 13,r 12,.BEQ)⟩,
   ⟨104, .base 0x00c588b3, .RTYPE (r 12,r 11,r 17,.ADD), .RTYPE (r 12,r 11,r 17,.ADD)⟩,
   ⟨108, .base 0x0008c883, .LOAD (0,r 17,r 17,true,1), .LOAD (0,r 17,r 17,true,1)⟩,
   ⟨112, .base 0x00c78833, .RTYPE (r 12,r 15,r 16,.ADD), .RTYPE (r 12,r 15,r 16,.ADD)⟩,
   ⟨116, .base 0x01180023, .STORE (0,r 17,r 16,1), .STORE (0,r 17,r 16,1)⟩,
   ⟨120, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨124, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨128, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨132, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨136, .base 0x00100513, .ITYPE (1,r 0,r 10,.ADDI), .ITYPE (1,r 0,r 10,.ADDI)⟩,
   ⟨140, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 144

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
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

def siteAt (index : Fin 36) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 36) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 36) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 36) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 36) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.PeerTopic.RISCV64
