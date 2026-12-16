import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamMsProto

noncomputable section

namespace Libp2p.StreamMsProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf4010113, .ITYPE (-192,r 2,r 2,.ADDI), .ITYPE (-192,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x0005b283, .LOAD (0,r 11,r 5,false,8), .LOAD (0,r 11,r 5,false,8)⟩,
   ⟨12, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨16, .base 0x00513c23, .STORE (24,r 5,r 2,8), .STORE (24,r 5,r 2,8)⟩,
   ⟨20, .base 0x0085b583, .LOAD (8,r 11,r 11,false,8), .LOAD (8,r 11,r 11,false,8)⟩,
   ⟨24, .base 0x00b505b3, .RTYPE (r 11,r 10,r 11,.ADD), .RTYPE (r 11,r 10,r 11,.ADD)⟩,
   ⟨28, .base 0x0005b283, .LOAD (0,r 11,r 5,false,8), .LOAD (0,r 11,r 5,false,8)⟩,
   ⟨32, .base 0x02513023, .STORE (32,r 5,r 2,8), .STORE (32,r 5,r 2,8)⟩,
   ⟨36, .base 0x02013423, .STORE (40,r 0,r 2,8), .STORE (40,r 0,r 2,8)⟩,
   ⟨40, .base 0x00858593, .ITYPE (8,r 11,r 11,.ADDI), .ITYPE (8,r 11,r 11,.ADDI)⟩,
   ⟨44, .base 0x02010513, .ITYPE (32,r 2,r 10,.ADDI), .ITYPE (32,r 2,r 10,.ADDI)⟩,
   ⟨48, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨52, .base 0x99cfe0ef, .JAL (-7780,r 1), .JAL (-7780,r 1)⟩,
   ⟨56, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨60, .base 0x01813283, .LOAD (24,r 2,r 5,false,8), .LOAD (24,r 2,r 5,false,8)⟩,
   ⟨64, .base 0x03013303, .LOAD (48,r 2,r 6,false,8), .LOAD (48,r 2,r 6,false,8)⟩,
   ⟨68, .base 0x02013023, .STORE (32,r 0,r 2,8), .STORE (32,r 0,r 2,8)⟩,
   ⟨72, .base 0x02613423, .STORE (40,r 6,r 2,8), .STORE (40,r 6,r 2,8)⟩,
   ⟨76, .base 0x02513823, .STORE (48,r 5,r 2,8), .STORE (48,r 5,r 2,8)⟩,
   ⟨80, .base 0x02010593, .ITYPE (32,r 2,r 11,.ADDI), .ITYPE (32,r 2,r 11,.ADDI)⟩,
   ⟨84, .base 0x03810613, .ITYPE (56,r 2,r 12,.ADDI), .ITYPE (56,r 2,r 12,.ADDI)⟩,
   ⟨88, .base 0x0380d0ef, .JAL (53304,r 1), .JAL (53304,r 1)⟩,
   ⟨92, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨96, .base 0x0c010113, .ITYPE (192,r 2,r 2,.ADDI), .ITYPE (192,r 2,r 2,.ADDI)⟩,
   ⟨100, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 104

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
  | .Regidx 16 => s.regs.get? .x16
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

def siteAt (index : Fin 26) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 26) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 26) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 26) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 26) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamMsProto.RISCV64
