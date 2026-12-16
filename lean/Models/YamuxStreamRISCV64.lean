import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.YamuxStream

noncomputable section

namespace Libp2p.YamuxStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfb010113, .ITYPE (4016,r 2,r 2,.ADDI), .ITYPE (4016,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨20, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨24, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨28, .base 0x04d13023, .STORE (64,r 13,r 2,8), .STORE (64,r 13,r 2,8)⟩,
   ⟨32, .base 0x5f06b703, .LOAD (1520,r 13,r 14,false,8), .LOAD (1520,r 13,r 14,false,8)⟩,
   ⟨36, .base 0x02e13423, .STORE (40,r 14,r 2,8), .STORE (40,r 14,r 2,8)⟩,
   ⟨40, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨44, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨48, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨52, .base 0x02e13c23, .STORE (56,r 14,r 2,8), .STORE (56,r 14,r 2,8)⟩,
   ⟨56, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨60, .base 0xc75ff0ef, .JAL (2096244,r 1), .JAL (2096244,r 1)⟩,
   ⟨64, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨68, .base 0x00063683, .LOAD (0,r 12,r 13,false,8), .LOAD (0,r 12,r 13,false,8)⟩,
   ⟨72, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨76, .base 0x00070e63, .BTYPE (28,r 0,r 14,.BEQ), .BTYPE (28,r 0,r 14,.BEQ)⟩,
   ⟨80, .base 0x0a069463, .BTYPE (168,r 0,r 13,.BNE), .BTYPE (168,r 0,r 13,.BNE)⟩,
   ⟨84, .base 0x02013c23, .STORE (56,r 0,r 2,8), .STORE (56,r 0,r 2,8)⟩,
   ⟨88, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨92, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨96, .base 0xc51ff0ef, .JAL (2096208,r 1), .JAL (2096208,r 1)⟩,
   ⟨100, .base 0x0940006f, .JAL (148,r 0), .JAL (148,r 0)⟩,
   ⟨104, .base 0x08069463, .BTYPE (136,r 0,r 13,.BNE), .BTYPE (136,r 0,r 13,.BNE)⟩,
   ⟨108, .base 0x04013683, .LOAD (64,r 2,r 13,false,8), .LOAD (64,r 2,r 13,false,8)⟩,
   ⟨112, .base 0x0086b703, .LOAD (8,r 13,r 14,false,8), .LOAD (8,r 13,r 14,false,8)⟩,
   ⟨116, .base 0x03013783, .LOAD (48,r 2,r 15,false,8), .LOAD (48,r 2,r 15,false,8)⟩,
   ⟨120, .base 0x00f74733, .RTYPE (r 15,r 14,r 14,.XOR), .RTYPE (r 15,r 14,r 14,.XOR)⟩,
   ⟨124, .base 0x00177713, .ITYPE (1,r 14,r 14,.ANDI), .ITYPE (1,r 14,r 14,.ANDI)⟩,
   ⟨128, .base 0x06070863, .BTYPE (112,r 0,r 14,.BEQ), .BTYPE (112,r 0,r 14,.BEQ)⟩,
   ⟨132, .base 0x6006b703, .LOAD (1536,r 13,r 14,false,8), .LOAD (1536,r 13,r 14,false,8)⟩,
   ⟨136, .base 0x10000793, .ITYPE (256,r 0,r 15,.ADDI), .ITYPE (256,r 0,r 15,.ADDI)⟩,
   ⟨140, .base 0x04f77863, .BTYPE (80,r 15,r 14,.BGEU), .BTYPE (80,r 15,r 14,.BGEU)⟩,
   ⟨144, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨148, .base 0x04e13423, .STORE (72,r 14,r 2,8), .STORE (72,r 14,r 2,8)⟩,
   ⟨152, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨156, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨160, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨164, .base 0x02e13423, .STORE (40,r 14,r 2,8), .STORE (40,r 14,r 2,8)⟩,
   ⟨168, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨172, .base 0xff4ff0ef, .JAL (2095092,r 1), .JAL (2095092,r 1)⟩,
   ⟨176, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨180, .base 0x00063683, .LOAD (0,r 12,r 13,false,8), .LOAD (0,r 12,r 13,false,8)⟩,
   ⟨184, .base 0x02068263, .BTYPE (36,r 0,r 13,.BEQ), .BTYPE (36,r 0,r 13,.BEQ)⟩,
   ⟨188, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨192, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨196, .base 0x00400713, .ITYPE (4,r 0,r 14,.ADDI), .ITYPE (4,r 0,r 14,.ADDI)⟩,
   ⟨200, .base 0x00e6bc23, .STORE (24,r 14,r 13,8), .STORE (24,r 14,r 13,8)⟩,
   ⟨204, .base 0x04013683, .LOAD (64,r 2,r 13,false,8), .LOAD (64,r 2,r 13,false,8)⟩,
   ⟨208, .base 0x04813703, .LOAD (72,r 2,r 14,false,8), .LOAD (72,r 2,r 14,false,8)⟩,
   ⟨212, .base 0x60e6b023, .STORE (1536,r 14,r 13,8), .STORE (1536,r 14,r 13,8)⟩,
   ⟨216, .base 0x0200006f, .JAL (32,r 0), .JAL (32,r 0)⟩,
   ⟨220, .base 0x04013503, .LOAD (64,r 2,r 10,false,8), .LOAD (64,r 2,r 10,false,8)⟩,
   ⟨224, .base 0x66050513, .ITYPE (1632,r 10,r 10,.ADDI), .ITYPE (1632,r 10,r 10,.ADDI)⟩,
   ⟨228, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨232, .base 0xc19ff0ef, .JAL (2096152,r 1), .JAL (2096152,r 1)⟩,
   ⟨236, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨240, .base 0xfff00713, .ITYPE (4095,r 0,r 14,.ADDI), .ITYPE (4095,r 0,r 14,.ADDI)⟩,
   ⟨244, .base 0x00e63023, .STORE (0,r 14,r 12,8), .STORE (0,r 14,r 12,8)⟩,
   ⟨248, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨252, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨256, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨260, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 264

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

def siteAt (index : Fin 66) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 66) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 66) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 66) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 66) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.YamuxStream.RISCV64
