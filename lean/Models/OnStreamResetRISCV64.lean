import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnStreamReset

noncomputable section

namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private def multiply : instruction :=
  .MUL (r 16, r 15, r 15,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

def sites : List Site :=
  [⟨0, .compressed 0x1141, .C_ADDI (-16, r 2), .ITYPE (-16, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0x6998, .C_LD (2, c 3, c 6), .LOAD (16, r 11, r 14, false, 8)⟩,
   ⟨6, .base 0x02071793, .SHIFTIOP (32, r 14, r 15, .SLLI), .SHIFTIOP (32, r 14, r 15, .SLLI)⟩,
   ⟨10, .compressed 0x9381, .C_SRLI (32, c 7), .SHIFTIOP (32, r 15, r 15, .SRLI)⟩,
   ⟨12, .base 0x52853803, .LOAD (1320, r 10, r 16, false, 8), .LOAD (1320, r 10, r 16, false, 8)⟩,
   ⟨16, .base 0x0507f763, .BTYPE (78, r 16, r 15, .BGEU), .BTYPE (78, r 16, r 15, .BGEU)⟩,
   ⟨20, .base 0x17000813, .ITYPE (368, r 0, r 16, .ADDI), .ITYPE (368, r 0, r 16, .ADDI)⟩,
   ⟨24, .base 0x030787b3, multiply, multiply⟩,
   ⟨28, .base 0x52053803, .LOAD (1312, r 10, r 16, false, 8), .LOAD (1312, r 10, r 16, false, 8)⟩,
   ⟨32, .compressed 0x97c2, .C_ADD (r 15, r 16), .RTYPE (r 16, r 15, r 15, .ADD)⟩,
   ⟨34, .base 0x00f503b3, .RTYPE (r 15, r 10, r 7, .ADD), .RTYPE (r 15, r 10, r 7, .ADD)⟩,
   ⟨38, .base 0x0003be03, .LOAD (0, r 7, r 28, false, 8), .LOAD (0, r 7, r 28, false, 8)⟩,
   ⟨42, .base 0x020e1293, .SHIFTIOP (32, r 28, r 5, .SLLI), .SHIFTIOP (32, r 28, r 5, .SLLI)⟩,
   ⟨46, .base 0x0202d293, .SHIFTIOP (32, r 5, r 5, .SRLI), .SHIFTIOP (32, r 5, r 5, .SRLI)⟩,
   ⟨50, .compressed 0x9301, .C_SRLI (32, c 6), .SHIFTIOP (32, r 14, r 14, .SRLI)⟩,
   ⟨52, .base 0x02e29563, .BTYPE (42, r 14, r 5, .BNE), .BTYPE (42, r 14, r 5, .BNE)⟩,
   ⟨56, .base 0x020e5e13, .SHIFTIOP (32, r 28, r 28, .SRLI), .SHIFTIOP (32, r 28, r 28, .SRLI)⟩,
   ⟨60, .base 0x020e0163, .BTYPE (34, r 0, r 28, .BEQ), .BTYPE (34, r 0, r 28, .BEQ)⟩,
   ⟨64, .base 0x0203be03, .LOAD (32, r 7, r 28, false, 8), .LOAD (32, r 7, r 28, false, 8)⟩,
   ⟨68, .compressed 0x4e8d, .C_LI (3, r 29), .ITYPE (3, r 0, r 29, .ADDI)⟩,
   ⟨70, .base 0x01de1c63, .BTYPE (24, r 29, r 28, .BNE), .BTYPE (24, r 29, r 28, .BNE)⟩,
   ⟨74, .base 0x0183be03, .LOAD (24, r 7, r 28, false, 8), .LOAD (24, r 7, r 28, false, 8)⟩,
   ⟨78, .base 0x080e7e93, .ITYPE (128, r 28, r 29, .ANDI), .ITYPE (128, r 28, r 29, .ANDI)⟩,
   ⟨82, .base 0x000e8663, .BTYPE (12, r 0, r 29, .BEQ), .BTYPE (12, r 0, r 29, .BEQ)⟩,
   ⟨86, .compressed 0xe43e, .C_SDSP (1, r 15), .STORE (8, r 15, r 2, 8)⟩,
   ⟨88, .compressed 0x002c, .C_ADDI4SPN (c 3, 2), .ITYPE (8, r 2, r 11, .ADDI)⟩,
   ⟨90, .base 0x106000ef, .JAL (262, r 1), .JAL (262, r 1)⟩,
   ⟨94, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨96, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨98, .compressed 0x0141, .C_ADDI (16, r 2), .ITYPE (16, r 2, r 2, .ADDI)⟩,
   ⟨100, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_ADDI (offset, dest) => some (execute_C_ADDI offset dest)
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

end Libp2p.OnStreamReset.RISCV64
