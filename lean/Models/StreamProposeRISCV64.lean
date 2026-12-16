import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamPropose

noncomputable section

namespace Libp2p.StreamPropose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfc010113, .ITYPE (-64,r 2,r 2,.ADDI), .ITYPE (-64,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x0005b283, .LOAD (0,r 11,r 5,false,8), .LOAD (0,r 11,r 5,false,8)⟩,
   ⟨12, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨16, .base 0x00513c23, .STORE (24,r 5,r 2,8), .STORE (24,r 5,r 2,8)⟩,
   ⟨20, .base 0x00550333, .RTYPE (r 5,r 10,r 6,.ADD), .RTYPE (r 5,r 10,r 6,.ADD)⟩,
   ⟨24, .base 0x12033383, .LOAD (288,r 6,r 7,false,8), .LOAD (288,r 6,r 7,false,8)⟩,
   ⟨28, .base 0x02039863, .BTYPE (48,r 0,r 7,.BNE), .BTYPE (48,r 0,r 7,.BNE)⟩,
   ⟨32, .base 0x13030593, .ITYPE (304,r 6,r 11,.ADDI), .ITYPE (304,r 6,r 11,.ADDI)⟩,
   ⟨36, .base 0x20850513, .ITYPE (520,r 10,r 10,.ADDI), .ITYPE (520,r 10,r 10,.ADDI)⟩,
   ⟨40, .base 0x02810613, .ITYPE (40,r 2,r 12,.ADDI), .ITYPE (40,r 2,r 12,.ADDI)⟩,
   ⟨44, .base 0x294000ef, .JAL (660,r 1), .JAL (660,r 1)⟩,
   ⟨48, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨52, .base 0x00f00293, .ITYPE (15,r 0,r 5,.ADDI), .ITYPE (15,r 0,r 5,.ADDI)⟩,
   ⟨56, .base 0x02513023, .STORE (32,r 5,r 2,8), .STORE (32,r 5,r 2,8)⟩,
   ⟨60, .base 0x01810593, .ITYPE (24,r 2,r 11,.ADDI), .ITYPE (24,r 2,r 11,.ADDI)⟩,
   ⟨64, .base 0x02810613, .ITYPE (40,r 2,r 12,.ADDI), .ITYPE (40,r 2,r 12,.ADDI)⟩,
   ⟨68, .base 0x0cc000ef, .JAL (204,r 1), .JAL (204,r 1)⟩,
   ⟨72, .base 0x0200006f, .JAL (32,r 0), .JAL (32,r 0)⟩,
   ⟨76, .base 0x13033e03, .LOAD (304,r 6,r 28,false,8), .LOAD (304,r 6,r 28,false,8)⟩,
   ⟨80, .base 0x08800e93, .ITYPE (136,r 0,r 29,.ADDI), .ITYPE (136,r 0,r 29,.ADDI)⟩,
   ⟨84, .base 0x03de0e33, .MUL (r 29, r 28, r 28, ⟨.Low, .Signed, .Signed⟩), .MUL (r 29, r 28, r 28, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨88, .base 0x01c383b3, .RTYPE (r 28,r 7,r 7,.ADD), .RTYPE (r 28,r 7,r 7,.ADD)⟩,
   ⟨92, .base 0x02713023, .STORE (32,r 7,r 2,8), .STORE (32,r 7,r 2,8)⟩,
   ⟨96, .base 0x01810593, .ITYPE (24,r 2,r 11,.ADDI), .ITYPE (24,r 2,r 11,.ADDI)⟩,
   ⟨100, .base 0x10c000ef, .JAL (268,r 1), .JAL (268,r 1)⟩,
   ⟨104, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨108, .base 0x04010113, .ITYPE (64,r 2,r 2,.ADDI), .ITYPE (64,r 2,r 2,.ADDI)⟩,
   ⟨112, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 116

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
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

def siteAt (index : Fin 29) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 29) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 29) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 29) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 29) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamPropose.RISCV64
