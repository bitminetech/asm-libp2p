import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamFree

noncomputable section

namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfe010113, .ITYPE (4064,r 2,r 2,.ADDI), .ITYPE (4064,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨16, .base 0xeb1f20ef, .JAL (2043568,r 1), .JAL (2043568,r 1)⟩,
   ⟨20, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨24, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨28, .base 0x00858593, .ITYPE (8,r 11,r 11,.ADDI), .ITYPE (8,r 11,r 11,.ADDI)⟩,
   ⟨32, .base 0xa11ec0ef, .JAL (2017808,r 1), .JAL (2017808,r 1)⟩,
   ⟨36, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨40, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨44, .base 0x01058593, .ITYPE (16,r 11,r 11,.ADDI), .ITYPE (16,r 11,r 11,.ADDI)⟩,
   ⟨48, .base 0xa01ec0ef, .JAL (2017792,r 1), .JAL (2017792,r 1)⟩,
   ⟨52, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨56, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨60, .base 0x0005b603, .LOAD (0,r 11,r 12,false,8), .LOAD (0,r 11,r 12,false,8)⟩,
   ⟨64, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨68, .base 0x0405b683, .LOAD (64,r 11,r 13,false,8), .LOAD (64,r 11,r 13,false,8)⟩,
   ⟨72, .base 0x00d63c23, .STORE (24,r 13,r 12,8), .STORE (24,r 13,r 12,8)⟩,
   ⟨76, .base 0x0485b683, .LOAD (72,r 11,r 13,false,8), .LOAD (72,r 11,r 13,false,8)⟩,
   ⟨80, .base 0x06d63023, .STORE (96,r 13,r 12,8), .STORE (96,r 13,r 12,8)⟩,
   ⟨84, .base 0x0505b683, .LOAD (80,r 11,r 13,false,8), .LOAD (80,r 11,r 13,false,8)⟩,
   ⟨88, .base 0x06d63423, .STORE (104,r 13,r 12,8), .STORE (104,r 13,r 12,8)⟩,
   ⟨92, .base 0x0585b683, .LOAD (88,r 11,r 13,false,8), .LOAD (88,r 11,r 13,false,8)⟩,
   ⟨96, .base 0x00d63023, .STORE (0,r 13,r 12,8), .STORE (0,r 13,r 12,8)⟩,
   ⟨100, .base 0x0285b603, .LOAD (40,r 11,r 12,false,8), .LOAD (40,r 11,r 12,false,8)⟩,
   ⟨104, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨108, .base 0x0605b683, .LOAD (96,r 11,r 13,false,8), .LOAD (96,r 11,r 13,false,8)⟩,
   ⟨112, .base 0x00d63023, .STORE (0,r 13,r 12,8), .STORE (0,r 13,r 12,8)⟩,
   ⟨116, .base 0x0305b603, .LOAD (48,r 11,r 12,false,8), .LOAD (48,r 11,r 12,false,8)⟩,
   ⟨120, .base 0x00060863, .BTYPE (16,r 0,r 12,.BEQ), .BTYPE (16,r 0,r 12,.BEQ)⟩,
   ⟨124, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨128, .base 0x0685b683, .LOAD (104,r 11,r 13,false,8), .LOAD (104,r 11,r 13,false,8)⟩,
   ⟨132, .base 0x00d63023, .STORE (0,r 13,r 12,8), .STORE (0,r 13,r 12,8)⟩,
   ⟨136, .base 0x0205b603, .LOAD (32,r 11,r 12,false,8), .LOAD (32,r 11,r 12,false,8)⟩,
   ⟨140, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨144, .base 0x0705b683, .LOAD (112,r 11,r 13,false,8), .LOAD (112,r 11,r 13,false,8)⟩,
   ⟨148, .base 0xfff68693, .ITYPE (4095,r 13,r 13,.ADDI), .ITYPE (4095,r 13,r 13,.ADDI)⟩,
   ⟨152, .base 0x5ed63c23, .STORE (1528,r 13,r 12,8), .STORE (1528,r 13,r 12,8)⟩,
   ⟨156, .base 0x0185b703, .LOAD (24,r 11,r 14,false,8), .LOAD (24,r 11,r 14,false,8)⟩,
   ⟨160, .base 0x0785b683, .LOAD (120,r 11,r 13,false,8), .LOAD (120,r 11,r 13,false,8)⟩,
   ⟨164, .base 0x00e6c7b3, .RTYPE (r 14,r 13,r 15,.XOR), .RTYPE (r 14,r 13,r 15,.XOR)⟩,
   ⟨168, .base 0x0017b793, .ITYPE (1,r 15,r 15,.SLTIU), .ITYPE (1,r 15,r 15,.SLTIU)⟩,
   ⟨172, .base 0x40f007b3, .RTYPE (r 15,r 0,r 15,.SUB), .RTYPE (r 15,r 0,r 15,.SUB)⟩,
   ⟨176, .base 0x00f6e6b3, .RTYPE (r 15,r 13,r 13,.OR), .RTYPE (r 15,r 13,r 13,.OR)⟩,
   ⟨180, .base 0x60d63423, .STORE (1544,r 13,r 12,8), .STORE (1544,r 13,r 12,8)⟩,
   ⟨184, .base 0x0805b683, .LOAD (128,r 11,r 13,false,8), .LOAD (128,r 11,r 13,false,8)⟩,
   ⟨188, .base 0x00e6c7b3, .RTYPE (r 14,r 13,r 15,.XOR), .RTYPE (r 14,r 13,r 15,.XOR)⟩,
   ⟨192, .base 0x0017b793, .ITYPE (1,r 15,r 15,.SLTIU), .ITYPE (1,r 15,r 15,.SLTIU)⟩,
   ⟨196, .base 0x40f007b3, .RTYPE (r 15,r 0,r 15,.SUB), .RTYPE (r 15,r 0,r 15,.SUB)⟩,
   ⟨200, .base 0x00f6e6b3, .RTYPE (r 15,r 13,r 13,.OR), .RTYPE (r 15,r 13,r 13,.OR)⟩,
   ⟨204, .base 0x5ad63c23, .STORE (1464,r 13,r 12,8), .STORE (1464,r 13,r 12,8)⟩,
   ⟨208, .base 0x0385b603, .LOAD (56,r 11,r 12,false,8), .LOAD (56,r 11,r 12,false,8)⟩,
   ⟨212, .base 0x04060663, .BTYPE (76,r 0,r 12,.BEQ), .BTYPE (76,r 0,r 12,.BEQ)⟩,
   ⟨216, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨220, .base 0x0885b683, .LOAD (136,r 11,r 13,false,8), .LOAD (136,r 11,r 13,false,8)⟩,
   ⟨224, .base 0x00e6c7b3, .RTYPE (r 14,r 13,r 15,.XOR), .RTYPE (r 14,r 13,r 15,.XOR)⟩,
   ⟨228, .base 0x0017b793, .ITYPE (1,r 15,r 15,.SLTIU), .ITYPE (1,r 15,r 15,.SLTIU)⟩,
   ⟨232, .base 0x40f007b3, .RTYPE (r 15,r 0,r 15,.SUB), .RTYPE (r 15,r 0,r 15,.SUB)⟩,
   ⟨236, .base 0x00f6e6b3, .RTYPE (r 15,r 13,r 13,.OR), .RTYPE (r 15,r 13,r 13,.OR)⟩,
   ⟨240, .base 0x04d63823, .STORE (80,r 13,r 12,8), .STORE (80,r 13,r 12,8)⟩,
   ⟨244, .base 0x0985b683, .LOAD (152,r 11,r 13,false,8), .LOAD (152,r 11,r 13,false,8)⟩,
   ⟨248, .base 0x00e7f793, .ITYPE (14,r 15,r 15,.ANDI), .ITYPE (14,r 15,r 15,.ANDI)⟩,
   ⟨252, .base 0xfff7c793, .ITYPE (4095,r 15,r 15,.XORI), .ITYPE (4095,r 15,r 15,.XORI)⟩,
   ⟨256, .base 0x00f6f6b3, .RTYPE (r 15,r 13,r 13,.AND), .RTYPE (r 15,r 13,r 13,.AND)⟩,
   ⟨260, .base 0x04d63423, .STORE (72,r 13,r 12,8), .STORE (72,r 13,r 12,8)⟩,
   ⟨264, .base 0x0905b683, .LOAD (144,r 11,r 13,false,8), .LOAD (144,r 11,r 13,false,8)⟩,
   ⟨268, .base 0x00e6c7b3, .RTYPE (r 14,r 13,r 15,.XOR), .RTYPE (r 14,r 13,r 15,.XOR)⟩,
   ⟨272, .base 0x0017b793, .ITYPE (1,r 15,r 15,.SLTIU), .ITYPE (1,r 15,r 15,.SLTIU)⟩,
   ⟨276, .base 0x40f007b3, .RTYPE (r 15,r 0,r 15,.SUB), .RTYPE (r 15,r 0,r 15,.SUB)⟩,
   ⟨280, .base 0x00f6e6b3, .RTYPE (r 15,r 13,r 13,.OR), .RTYPE (r 15,r 13,r 13,.OR)⟩,
   ⟨284, .base 0x04d63c23, .STORE (88,r 13,r 12,8), .STORE (88,r 13,r 12,8)⟩,
   ⟨288, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨292, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨296, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨300, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 304

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 14 => s.regs.get? .x14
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

def siteAt (index : Fin 76) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 76) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 76) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 76) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 76) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamFree.RISCV64
