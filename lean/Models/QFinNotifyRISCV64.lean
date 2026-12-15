import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamRemoteFin

noncomputable section

namespace Libp2p.QFinNotify.RISCV64
open Libp2p.StreamRemoteFin hiding word
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev word := BitVec.ofNat 64
abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x6d14, .C_LD (3, c 2, c 5), .LOAD (24, r 10, r 13, false, 8)⟩,
   ⟨2, .base 0x0406f713, .ITYPE (64, r 13, r 14, .ANDI), .ITYPE (64, r 13, r 14, .ANDI)⟩,
   ⟨6, .compressed 0xeb29, .C_BNEZ (41, c 6), .BTYPE (82, r 0, r 14, .BNE)⟩,
   ⟨8, .base 0x0406e693, .ITYPE (64, r 13, r 13, .ORI), .ITYPE (64, r 13, r 13, .ORI)⟩,
   ⟨12, .base 0x0106f713, .ITYPE (16, r 13, r 14, .ANDI), .ITYPE (16, r 13, r 14, .ANDI)⟩,
   ⟨16, .compressed 0xc319, .C_BEQZ (3, c 6), .BTYPE (6, r 0, r 14, .BEQ)⟩,
   ⟨18, .base 0x1006e693, .ITYPE (256, r 13, r 13, .ORI), .ITYPE (256, r 13, r 13, .ORI)⟩,
   ⟨22, .compressed 0x7118, .C_LD (4, c 2, c 6), .LOAD (32, r 10, r 14, false, 8)⟩,
   ⟨24, .compressed 0x478d, .C_LI (3, r 15), .ITYPE (3, r 0, r 15, .ADDI)⟩,
   ⟨26, .base 0x00f70863, .BTYPE (16, r 15, r 14, .BEQ), .BTYPE (16, r 15, r 14, .BEQ)⟩,
   ⟨30, .compressed 0x4789, .C_LI (2, r 15), .ITYPE (2, r 0, r 15, .ADDI)⟩,
   ⟨32, .base 0x02f77b63, .BTYPE (54, r 15, r 14, .BGEU), .BTYPE (54, r 15, r 14, .BGEU)⟩,
   ⟨36, .base 0x0086e693, .ITYPE (8, r 13, r 13, .ORI), .ITYPE (8, r 13, r 13, .ORI)⟩,
   ⟨40, .compressed 0xa03d, .C_J 23, .JAL (46, r 0)⟩,
   ⟨42, .base 0x0806f713, .ITYPE (128, r 13, r 14, .ANDI), .ITYPE (128, r 13, r 14, .ANDI)⟩,
   ⟨46, .compressed 0xc705, .C_BEQZ (20, c 6), .BTYPE (40, r 0, r 14, .BEQ)⟩,
   ⟨48, .compressed 0x6198, .C_LD (0, c 3, c 6), .LOAD (0, r 11, r 14, false, 8)⟩,
   ⟨50, .compressed 0x659c, .C_LD (1, c 3, c 7), .LOAD (8, r 11, r 15, false, 8)⟩,
   ⟨52, .base 0x0105b803, .LOAD (16, r 11, r 16, false, 8), .LOAD (16, r 11, r 16, false, 8)⟩,
   ⟨56, .compressed 0x97c2, .C_ADD (r 15, r 16), .RTYPE (r 16, r 15, r 15, .ADD)⟩,
   ⟨58, .compressed 0x8f1d, .C_SUB (c 6, c 7), .RTYPE (r 15, r 14, r 14, .SUB)⟩,
   ⟨60, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨62, .base 0x01176f63, .BTYPE (30, r 17, r 14, .BLTU), .BTYPE (30, r 17, r 14, .BLTU)⟩,
   ⟨66, .compressed 0x97ae, .C_ADD (r 15, r 11), .RTYPE (r 11, r 15, r 15, .ADD)⟩,
   ⟨68, .compressed 0x0861, .C_ADDI (24, r 16), .ITYPE (24, r 16, r 16, .ADDI)⟩,
   ⟨70, .compressed 0x8616, .C_MV (r 12, r 5), .RTYPE (r 5, r 0, r 12, .ADD)⟩,
   ⟨72, .compressed 0x4739, .C_LI (14, r 14), .ITYPE (14, r 0, r 14, .ADDI)⟩,
   ⟨74, .base 0x0105b823, .STORE (16, r 16, r 11, 8), .STORE (16, r 16, r 11, 8)⟩,
   ⟨78, .base 0x0117b023, .STORE (0, r 17, r 15, 8), .STORE (0, r 17, r 15, 8)⟩,
   ⟨82, .compressed 0xe798, .C_SD (1, c 7, c 6), .STORE (8, r 14, r 15, 8)⟩,
   ⟨84, .compressed 0xeb90, .C_SD (2, c 7, c 4), .STORE (16, r 12, r 15, 8)⟩,
   ⟨86, .compressed 0xed14, .C_SD (3, c 2, c 5), .STORE (24, r 13, r 10, 8)⟩,
   ⟨88, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨90, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨92, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨94, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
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
  | .compressed raw => .F_RVC raw
  | .base raw => .F_Base raw

def executableExtent : Nat := 98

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

end Libp2p.QFinNotify.RISCV64
