import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.QuicConfig

noncomputable section

namespace Libp2p.QuicConfig.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .base 0x0c000693, .ITYPE (192, r 0, r 13, .ADDI), .ITYPE (192, r 0, r 13, .ADDI)⟩,
   ⟨4, .compressed 0xe194, .C_SD (0, c 3, c 5), .STORE (0, r 13, r 11, 8)⟩,
   ⟨6, .compressed 0x4685, .C_LI (1, r 13), .ITYPE (1, r 0, r 13, .ADDI)⟩,
   ⟨8, .compressed 0xe594, .C_SD (1, c 3, c 5), .STORE (8, r 13, r 11, 8)⟩,
   ⟨10, .compressed 0x6514, .C_LD (1, c 2, c 5), .LOAD (8, r 10, r 13, false, 8)⟩,
   ⟨12, .compressed 0xe994, .C_SD (2, c 3, c 5), .STORE (16, r 13, r 11, 8)⟩,
   ⟨14, .compressed 0x6914, .C_LD (2, c 2, c 5), .LOAD (16, r 10, r 13, false, 8)⟩,
   ⟨16, .compressed 0xed94, .C_SD (3, c 3, c 5), .STORE (24, r 13, r 11, 8)⟩,
   ⟨18, .compressed 0x6d14, .C_LD (3, c 2, c 5), .LOAD (24, r 10, r 13, false, 8)⟩,
   ⟨20, .compressed 0xf194, .C_SD (4, c 3, c 5), .STORE (32, r 13, r 11, 8)⟩,
   ⟨22, .compressed 0x7114, .C_LD (4, c 2, c 5), .LOAD (32, r 10, r 13, false, 8)⟩,
   ⟨24, .compressed 0xf594, .C_SD (5, c 3, c 5), .STORE (40, r 13, r 11, 8)⟩,
   ⟨26, .compressed 0x7514, .C_LD (5, c 2, c 5), .LOAD (40, r 10, r 13, false, 8)⟩,
   ⟨28, .compressed 0xf994, .C_SD (6, c 3, c 5), .STORE (48, r 13, r 11, 8)⟩,
   ⟨30, .compressed 0x6d34, .C_LD (11, c 2, c 5), .LOAD (88, r 10, r 13, false, 8)⟩,
   ⟨32, .compressed 0xfd94, .C_SD (7, c 3, c 5), .STORE (56, r 13, r 11, 8)⟩,
   ⟨34, .compressed 0x7134, .C_LD (12, c 2, c 5), .LOAD (96, r 10, r 13, false, 8)⟩,
   ⟨36, .compressed 0xe1b4, .C_SD (8, c 3, c 5), .STORE (64, r 13, r 11, 8)⟩,
   ⟨38, .base 0x2c853683, .LOAD (712, r 10, r 13, false, 8), .LOAD (712, r 10, r 13, false, 8)⟩,
   ⟨42, .compressed 0xe5b4, .C_SD (9, c 3, c 5), .STORE (72, r 13, r 11, 8)⟩,
   ⟨44, .base 0x2d053683, .LOAD (720, r 10, r 13, false, 8), .LOAD (720, r 10, r 13, false, 8)⟩,
   ⟨48, .compressed 0xe9b4, .C_SD (10, c 3, c 5), .STORE (80, r 13, r 11, 8)⟩,
   ⟨50, .compressed 0x7d54, .C_LD (23, c 2, c 5), .LOAD (184, r 10, r 13, false, 8)⟩,
   ⟨52, .compressed 0xedb4, .C_SD (11, c 3, c 5), .STORE (88, r 13, r 11, 8)⟩,
   ⟨54, .base 0x2d853683, .LOAD (728, r 10, r 13, false, 8), .LOAD (728, r 10, r 13, false, 8)⟩,
   ⟨58, .compressed 0xf1b4, .C_SD (12, c 3, c 5), .STORE (96, r 13, r 11, 8)⟩,
   ⟨60, .base 0x2e053683, .LOAD (736, r 10, r 13, false, 8), .LOAD (736, r 10, r 13, false, 8)⟩,
   ⟨64, .compressed 0xf5b4, .C_SD (13, c 3, c 5), .STORE (104, r 13, r 11, 8)⟩,
   ⟨66, .base 0x2e853683, .LOAD (744, r 10, r 13, false, 8), .LOAD (744, r 10, r 13, false, 8)⟩,
   ⟨70, .compressed 0xf9b4, .C_SD (14, c 3, c 5), .STORE (112, r 13, r 11, 8)⟩,
   ⟨72, .base 0x2f053683, .LOAD (752, r 10, r 13, false, 8), .LOAD (752, r 10, r 13, false, 8)⟩,
   ⟨76, .compressed 0xfdb4, .C_SD (15, c 3, c 5), .STORE (120, r 13, r 11, 8)⟩,
   ⟨78, .base 0x30053683, .LOAD (768, r 10, r 13, false, 8), .LOAD (768, r 10, r 13, false, 8)⟩,
   ⟨82, .compressed 0x4705, .C_LI (1, r 14), .ITYPE (1, r 0, r 14, .ADDI)⟩,
   ⟨84, .compressed 0x073a, .C_SLLI (14, r 14), .SHIFTIOP (14, r 14, r 14, .SLLI)⟩,
   ⟨86, .compressed 0x96ba, .C_ADD (r 13, r 14), .RTYPE (r 14, r 13, r 13, .ADD)⟩,
   ⟨88, .compressed 0xe1d4, .C_SD (16, c 3, c 5), .STORE (128, r 13, r 11, 8)⟩,
   ⟨90, .base 0x2c053683, .LOAD (704, r 10, r 13, false, 8), .LOAD (704, r 10, r 13, false, 8)⟩,
   ⟨94, .compressed 0x8285, .C_SRLI (1, c 5), .SHIFTIOP (1, r 13, r 13, .SRLI)⟩,
   ⟨96, .compressed 0x8a85, .C_ANDI (1, c 5), .ITYPE (1, r 13, r 13, .ANDI)⟩,
   ⟨98, .compressed 0xe5d4, .C_SD (17, c 3, c 5), .STORE (136, r 13, r 11, 8)⟩,
   ⟨100, .base 0x2f853683, .LOAD (760, r 10, r 13, false, 8), .LOAD (760, r 10, r 13, false, 8)⟩,
   ⟨104, .compressed 0xe9d4, .C_SD (18, c 3, c 5), .STORE (144, r 13, r 11, 8)⟩,
   ⟨106, .base 0x0805bc23, .STORE (152, r 0, r 11, 8), .STORE (152, r 0, r 11, 8)⟩,
   ⟨110, .base 0x0a05b023, .STORE (160, r 0, r 11, 8), .STORE (160, r 0, r 11, 8)⟩,
   ⟨114, .base 0x0a05b423, .STORE (168, r 0, r 11, 8), .STORE (168, r 0, r 11, 8)⟩,
   ⟨118, .base 0x0a05b823, .STORE (176, r 0, r 11, 8), .STORE (176, r 0, r 11, 8)⟩,
   ⟨122, .base 0x0a05bc23, .STORE (184, r 0, r 11, 8), .STORE (184, r 0, r 11, 8)⟩,
   ⟨126, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨128, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_ANDI (imm, dst) => some (execute_C_ANDI imm dst)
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

def executableExtent : Nat := 132

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 15 => s.regs.get? .x15
  | .Regidx 17 => s.regs.get? .x17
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

def siteAt (index : Fin 50) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 50) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 50) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 50) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 50) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.QuicConfig.RISCV64
