import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GSAlloc

noncomputable section

namespace Libp2p.GSAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00058613, .ITYPE (0,r 11,r 12,.ADDI), .ITYPE (0,r 11,r 12,.ADDI)⟩,
   ⟨4, .base 0x0085b583, .LOAD (8,r 11,r 11,false,8), .LOAD (8,r 11,r 11,false,8)⟩,
   ⟨8, .base 0x00600693, .ITYPE (6,r 0,r 13,.ADDI), .ITYPE (6,r 0,r 13,.ADDI)⟩,
   ⟨12, .base 0x04000713, .ITYPE (64,r 0,r 14,.ADDI), .ITYPE (64,r 0,r 14,.ADDI)⟩,
   ⟨16, .base 0x66850793, .ITYPE (1640,r 10,r 15,.ADDI), .ITYPE (1640,r 10,r 15,.ADDI)⟩,
   ⟨20, .base 0x5c053803, .LOAD (1472,r 10,r 16,false,8), .LOAD (1472,r 10,r 16,false,8)⟩,
   ⟨24, .base 0x0ce86663, .BTYPE (204,r 14,r 16,.BLTU), .BTYPE (204,r 14,r 16,.BLTU)⟩,
   ⟨28, .base 0xfd870893, .ITYPE (-40,r 14,r 17,.ADDI), .ITYPE (-40,r 14,r 17,.ADDI)⟩,
   ⟨32, .base 0x00b8fa63, .BTYPE (20,r 11,r 17,.BGEU), .BTYPE (20,r 11,r 17,.BGEU)⟩,
   ⟨36, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨40, .base 0x00e70733, .RTYPE (r 14,r 14,r 14,.ADD), .RTYPE (r 14,r 14,r 14,.ADD)⟩,
   ⟨44, .base 0x00878793, .ITYPE (8,r 15,r 15,.ADDI), .ITYPE (8,r 15,r 15,.ADDI)⟩,
   ⟨48, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨52, .base 0x00070593, .ITYPE (0,r 14,r 11,.ADDI), .ITYPE (0,r 14,r 11,.ADDI)⟩,
   ⟨56, .base 0xfff00393, .ITYPE (-1,r 0,r 7,.ADDI), .ITYPE (-1,r 0,r 7,.ADDI)⟩,
   ⟨60, .base 0x0007b883, .LOAD (0,r 15,r 17,false,8), .LOAD (0,r 15,r 17,false,8)⟩,
   ⟨64, .base 0x00789c63, .BTYPE (24,r 7,r 17,.BNE), .BTYPE (24,r 7,r 17,.BNE)⟩,
   ⟨68, .base 0x0b070063, .BTYPE (160,r 16,r 14,.BEQ), .BTYPE (160,r 16,r 14,.BEQ)⟩,
   ⟨72, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨76, .base 0x00e70733, .RTYPE (r 14,r 14,r 14,.ADD), .RTYPE (r 14,r 14,r 14,.ADD)⟩,
   ⟨80, .base 0x00878793, .ITYPE (8,r 15,r 15,.ADDI), .ITYPE (8,r 15,r 15,.ADDI)⟩,
   ⟨84, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨88, .base 0x5b853283, .LOAD (1464,r 10,r 5,false,8), .LOAD (1464,r 10,r 5,false,8)⟩,
   ⟨92, .base 0x011282b3, .RTYPE (r 17,r 5,r 5,.ADD), .RTYPE (r 17,r 5,r 5,.ADD)⟩,
   ⟨96, .base 0x01028313, .ITYPE (16,r 5,r 6,.ADDI), .ITYPE (16,r 5,r 6,.ADDI)⟩,
   ⟨100, .base 0x00663023, .STORE (0,r 6,r 12,8), .STORE (0,r 6,r 12,8)⟩,
   ⟨104, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨108, .base 0x0082b303, .LOAD (8,r 5,r 6,false,8), .LOAD (8,r 5,r 6,false,8)⟩,
   ⟨112, .base 0x0067b023, .STORE (0,r 6,r 15,8), .STORE (0,r 6,r 15,8)⟩,
   ⟨116, .base 0x00730863, .BTYPE (16,r 7,r 6,.BEQ), .BTYPE (16,r 7,r 6,.BEQ)⟩,
   ⟨120, .base 0x41130333, .RTYPE (r 17,r 6,r 6,.SUB), .RTYPE (r 17,r 6,r 6,.SUB)⟩,
   ⟨124, .base 0x00628333, .RTYPE (r 6,r 5,r 6,.ADD), .RTYPE (r 6,r 5,r 6,.ADD)⟩,
   ⟨128, .base 0x00733823, .STORE (16,r 7,r 6,8), .STORE (16,r 7,r 6,8)⟩,
   ⟨132, .base 0x00863303, .LOAD (8,r 12,r 6,false,8), .LOAD (8,r 12,r 6,false,8)⟩,
   ⟨136, .base 0x0072b823, .STORE (16,r 7,r 5,8), .STORE (16,r 7,r 5,8)⟩,
   ⟨140, .base 0x0062bc23, .STORE (24,r 6,r 5,8), .STORE (24,r 6,r 5,8)⟩,
   ⟨144, .base 0x0202b023, .STORE (32,r 0,r 5,8), .STORE (32,r 0,r 5,8)⟩,
   ⟨148, .base 0x02b70c63, .BTYPE (56,r 11,r 14,.BEQ), .BTYPE (56,r 11,r 14,.BEQ)⟩,
   ⟨152, .base 0xfff68693, .ITYPE (-1,r 13,r 13,.ADDI), .ITYPE (-1,r 13,r 13,.ADDI)⟩,
   ⟨156, .base 0x00175713, .SHIFTIOP (1,r 14,r 14,.SRLI), .SHIFTIOP (1,r 14,r 14,.SRLI)⟩,
   ⟨160, .base 0xff878793, .ITYPE (-8,r 15,r 15,.ADDI), .ITYPE (-8,r 15,r 15,.ADDI)⟩,
   ⟨164, .base 0x00e88333, .RTYPE (r 14,r 17,r 6,.ADD), .RTYPE (r 14,r 17,r 6,.ADD)⟩,
   ⟨168, .base 0x0067b023, .STORE (0,r 6,r 15,8), .STORE (0,r 6,r 15,8)⟩,
   ⟨172, .base 0x00e28333, .RTYPE (r 14,r 5,r 6,.ADD), .RTYPE (r 14,r 5,r 6,.ADD)⟩,
   ⟨176, .base 0x00100613, .ITYPE (1,r 0,r 12,.ADDI), .ITYPE (1,r 0,r 12,.ADDI)⟩,
   ⟨180, .base 0x02061613, .SHIFTIOP (32,r 12,r 12,.SLLI), .SHIFTIOP (32,r 12,r 12,.SLLI)⟩,
   ⟨184, .base 0x00d60633, .RTYPE (r 13,r 12,r 12,.ADD), .RTYPE (r 13,r 12,r 12,.ADD)⟩,
   ⟨188, .base 0x00c33023, .STORE (0,r 12,r 6,8), .STORE (0,r 12,r 6,8)⟩,
   ⟨192, .base 0x00733423, .STORE (8,r 7,r 6,8), .STORE (8,r 7,r 6,8)⟩,
   ⟨196, .base 0x00733823, .STORE (16,r 7,r 6,8), .STORE (16,r 7,r 6,8)⟩,
   ⟨200, .base 0xfcdff06f, .JAL (-52,r 0), .JAL (-52,r 0)⟩,
   ⟨204, .base 0x00d2b023, .STORE (0,r 13,r 5,8), .STORE (0,r 13,r 5,8)⟩,
   ⟨208, .base 0x7b853303, .LOAD (1976,r 10,r 6,false,8), .LOAD (1976,r 10,r 6,false,8)⟩,
   ⟨212, .base 0x00e30333, .RTYPE (r 14,r 6,r 6,.ADD), .RTYPE (r 14,r 6,r 6,.ADD)⟩,
   ⟨216, .base 0x7a653c23, .STORE (1976,r 6,r 10,8), .STORE (1976,r 6,r 10,8)⟩,
   ⟨220, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨224, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨228, .base 0x00063023, .STORE (0,r 0,r 12,8), .STORE (0,r 0,r 12,8)⟩,
   ⟨232, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨236, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 240

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 15 => s.regs.get? .x15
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

def siteAt (index : Fin 60) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 60) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 60) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 60) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 60) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.GSAlloc.RISCV64
