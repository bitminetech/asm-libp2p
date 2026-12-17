import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.MuxEndFrame

noncomputable section

namespace Libp2p.MuxEndFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xff010113, .ITYPE (4080,r 2,r 2,.ADDI), .ITYPE (4080,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x0b05b683, .LOAD (176,r 11,r 13,false,8), .LOAD (176,r 11,r 13,false,8)⟩,
   ⟨12, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨16, .base 0xfff00713, .ITYPE (4095,r 0,r 14,.ADDI), .ITYPE (4095,r 0,r 14,.ADDI)⟩,
   ⟨20, .base 0x5ae6bc23, .STORE (1464,r 14,r 13,8), .STORE (1464,r 14,r 13,8)⟩,
   ⟨24, .base 0x0b85b703, .LOAD (184,r 11,r 14,false,8), .LOAD (184,r 11,r 14,false,8)⟩,
   ⟨28, .base 0x02070c63, .BTYPE (56,r 0,r 14,.BEQ), .BTYPE (56,r 0,r 14,.BEQ)⟩,
   ⟨32, .base 0x5c86b703, .LOAD (1480,r 13,r 14,false,8), .LOAD (1480,r 13,r 14,false,8)⟩,
   ⟨36, .base 0x00877793, .ITYPE (8,r 14,r 15,.ANDI), .ITYPE (8,r 14,r 15,.ANDI)⟩,
   ⟨40, .base 0x02079463, .BTYPE (40,r 0,r 15,.BNE), .BTYPE (40,r 0,r 15,.BNE)⟩,
   ⟨44, .base 0x00477793, .ITYPE (4,r 14,r 15,.ANDI), .ITYPE (4,r 14,r 15,.ANDI)⟩,
   ⟨48, .base 0x02078263, .BTYPE (36,r 0,r 15,.BEQ), .BTYPE (36,r 0,r 15,.BEQ)⟩,
   ⟨52, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨56, .base 0x00d50533, .RTYPE (r 13,r 10,r 10,.ADD), .RTYPE (r 13,r 10,r 10,.ADD)⟩,
   ⟨60, .base 0x0a058693, .ITYPE (160,r 11,r 13,.ADDI), .ITYPE (160,r 11,r 13,.ADDI)⟩,
   ⟨64, .base 0x00060593, .ITYPE (0,r 12,r 11,.ADDI), .ITYPE (0,r 12,r 11,.ADDI)⟩,
   ⟨68, .base 0x00068613, .ITYPE (0,r 13,r 12,.ADDI), .ITYPE (0,r 13,r 12,.ADDI)⟩,
   ⟨72, .base 0xbc8f20ef, .JAL (2040776,r 1), .JAL (2040776,r 1)⟩,
   ⟨76, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨80, .base 0x970ff0ef, .JAL (2093424,r 1), .JAL (2093424,r 1)⟩,
   ⟨84, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨88, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨92, .base 0x01010113, .ITYPE (16,r 2,r 2,.ADDI), .ITYPE (16,r 2,r 2,.ADDI)⟩,
   ⟨96, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 100

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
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

def siteAt (index : Fin 25) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 25) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 25) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.MuxEndFrame.RISCV64
