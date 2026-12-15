import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.PeerEvict

noncomputable section

namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private def mul (b a dest : BitVec 5) : instruction :=
  .MUL (r b,r a,r dest,{ result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

def sites : List Site :=
  [⟨0, .base 0xff010113, .ITYPE (-16,r 2,r 2,.ADDI), .ITYPE (-16,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00853703, .LOAD (8,r 10,r 14,false,8), .LOAD (8,r 10,r 14,false,8)⟩,
   ⟨12, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨16, .base 0xfff00813, .ITYPE (-1,r 0,r 16,.ADDI), .ITYPE (-1,r 0,r 16,.ADDI)⟩,
   ⟨20, .base 0x0b800893, .ITYPE (184,r 0,r 17,.ADDI), .ITYPE (184,r 0,r 17,.ADDI)⟩,
   ⟨24, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨28, .base 0x02070663, .BTYPE (44,r 0,r 14,.BEQ), .BTYPE (44,r 0,r 14,.BEQ)⟩,
   ⟨32, .base 0xfff70713, .ITYPE (-1,r 14,r 14,.ADDI), .ITYPE (-1,r 14,r 14,.ADDI)⟩,
   ⟨36, .base 0x03170333, mul 17 14 6, mul 17 14 6⟩,
   ⟨40, .base 0x00660333, .RTYPE (r 6,r 12,r 6,.ADD), .RTYPE (r 6,r 12,r 6,.ADD)⟩,
   ⟨44, .base 0x00436383, .LOAD (4,r 6,r 7,true,4), .LOAD (4,r 6,r 7,true,4)⟩,
   ⟨48, .base 0xfe5396e3, .BTYPE (-20,r 5,r 7,.BNE), .BTYPE (-20,r 5,r 7,.BNE)⟩,
   ⟨52, .base 0x09833383, .LOAD (152,r 6,r 7,false,8), .LOAD (152,r 6,r 7,false,8)⟩,
   ⟨56, .base 0xfe7862e3, .BTYPE (-28,r 7,r 16,.BLTU), .BTYPE (-28,r 7,r 16,.BLTU)⟩,
   ⟨60, .base 0x00038813, .ITYPE (0,r 7,r 16,.ADDI), .ITYPE (0,r 7,r 16,.ADDI)⟩,
   ⟨64, .base 0x00170793, .ITYPE (1,r 14,r 15,.ADDI), .ITYPE (1,r 14,r 15,.ADDI)⟩,
   ⟨68, .base 0xfd9ff06f, .JAL (-40,r 0), .JAL (-40,r 0)⟩,
   ⟨72, .base 0x00f6b023, .STORE (0,r 15,r 13,8), .STORE (0,r 15,r 13,8)⟩,
   ⟨76, .base 0x02078263, .BTYPE (36,r 0,r 15,.BEQ), .BTYPE (36,r 0,r 15,.BEQ)⟩,
   ⟨80, .base 0xfff78793, .ITYPE (-1,r 15,r 15,.ADDI), .ITYPE (-1,r 15,r 15,.ADDI)⟩,
   ⟨84, .base 0x03178333, mul 17 15 6, mul 17 15 6⟩,
   ⟨88, .base 0x00660633, .RTYPE (r 6,r 12,r 12,.ADD), .RTYPE (r 6,r 12,r 12,.ADD)⟩,
   ⟨92, .base 0x00053703, .LOAD (0,r 10,r 14,false,8), .LOAD (0,r 10,r 14,false,8)⟩,
   ⟨96, .base 0x02f70733, mul 15 14 14, mul 15 14 14⟩,
   ⟨100, .base 0x00371713, .SHIFTIOP (3,r 14,r 14,.SLLI), .SHIFTIOP (3,r 14,r 14,.SLLI)⟩,
   ⟨104, .base 0x00e585b3, .RTYPE (r 14,r 11,r 11,.ADD), .RTYPE (r 14,r 11,r 11,.ADD)⟩,
   ⟨108, .base 0x044000ef, .JAL (68,r 1), .JAL (68,r 1)⟩,
   ⟨112, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨116, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨120, .base 0x01010113, .ITYPE (16,r 2,r 2,.ADDI), .ITYPE (16,r 2,r 2,.ADDI)⟩,
   ⟨124, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 128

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
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 5 => s.regs.get? .x5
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

def siteAt (index : Fin 32) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 32) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 32) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 32) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 32) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.PeerEvict.RISCV64
