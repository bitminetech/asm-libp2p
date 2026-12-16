import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.AddFromList

noncomputable section

namespace Libp2p.AddFromList.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf9010113, .ITYPE (3984,r 2,r 2,.ADDI), .ITYPE (3984,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨16, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨20, .base 0x04070463, .BTYPE (72,r 0,r 14,.BEQ), .BTYPE (72,r 0,r 14,.BEQ)⟩,
   ⟨24, .base 0x00066783, .LOAD (0,r 12,r 15,true,4), .LOAD (0,r 12,r 15,true,4)⟩,
   ⟨28, .base 0x00460613, .ITYPE (4,r 12,r 12,.ADDI), .ITYPE (4,r 12,r 12,.ADDI)⟩,
   ⟨32, .base 0xfff70713, .ITYPE (4095,r 14,r 14,.ADDI), .ITYPE (4095,r 14,r 14,.ADDI)⟩,
   ⟨36, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨40, .base 0x02e13023, .STORE (32,r 14,r 2,8), .STORE (32,r 14,r 2,8)⟩,
   ⟨44, .base 0x02f13823, .STORE (48,r 15,r 2,8), .STORE (48,r 15,r 2,8)⟩,
   ⟨48, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨52, .base 0x02d13c23, .STORE (56,r 13,r 2,8), .STORE (56,r 13,r 2,8)⟩,
   ⟨56, .base 0x0105b683, .LOAD (16,r 11,r 13,false,8), .LOAD (16,r 11,r 13,false,8)⟩,
   ⟨60, .base 0x04d13023, .STORE (64,r 13,r 2,8), .STORE (64,r 13,r 2,8)⟩,
   ⟨64, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨68, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨72, .base 0xf48fa0ef, .JAL (2074440,r 1), .JAL (2074440,r 1)⟩,
   ⟨76, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨80, .base 0x02013703, .LOAD (32,r 2,r 14,false,8), .LOAD (32,r 2,r 14,false,8)⟩,
   ⟨84, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨88, .base 0xfbdff06f, .JAL (2097084,r 0), .JAL (2097084,r 0)⟩,
   ⟨92, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨96, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨100, .base 0x07010113, .ITYPE (112,r 2,r 2,.ADDI), .ITYPE (112,r 2,r 2,.ADDI)⟩,
   ⟨104, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 108

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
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

def siteAt (index : Fin 27) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 27) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 27) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 27) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 27) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.AddFromList.RISCV64
