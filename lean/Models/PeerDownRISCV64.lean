import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.PeerDown

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfa010113, .ITYPE (4000,r 2,r 2,.ADDI), .ITYPE (4000,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x04113c23, .STORE (88,r 1,r 2,8), .STORE (88,r 1,r 2,8)⟩,
   ⟨8, .base 0x02a13823, .STORE (48,r 10,r 2,8), .STORE (48,r 10,r 2,8)⟩,
   ⟨12, .base 0x02b13c23, .STORE (56,r 11,r 2,8), .STORE (56,r 11,r 2,8)⟩,
   ⟨16, .base 0x04c13023, .STORE (64,r 12,r 2,8), .STORE (64,r 12,r 2,8)⟩,
   ⟨20, .base 0x0285b283, .LOAD (40,r 11,r 5,false,8), .LOAD (40,r 11,r 5,false,8)⟩,
   ⟨24, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨28, .base 0x04513423, .STORE (72,r 5,r 2,8), .STORE (72,r 5,r 2,8)⟩,
   ⟨32, .base 0xff0f60ef, .JAL (2058224,r 1), .JAL (2058224,r 1)⟩,
   ⟨36, .base 0x05000293, .ITYPE (80,r 0,r 5,.ADDI), .ITYPE (80,r 0,r 5,.ADDI)⟩,
   ⟨40, .base 0x00513023, .STORE (0,r 5,r 2,8), .STORE (0,r 5,r 2,8)⟩,
   ⟨44, .base 0x00800293, .ITYPE (8,r 0,r 5,.ADDI), .ITYPE (8,r 0,r 5,.ADDI)⟩,
   ⟨48, .base 0x00513423, .STORE (8,r 5,r 2,8), .STORE (8,r 5,r 2,8)⟩,
   ⟨52, .base 0x04013503, .LOAD (64,r 2,r 10,false,8), .LOAD (64,r 2,r 10,false,8)⟩,
   ⟨56, .base 0x00010593, .ITYPE (0,r 2,r 11,.ADDI), .ITYPE (0,r 2,r 11,.ADDI)⟩,
   ⟨60, .base 0xf94ec0ef, .JAL (2017172,r 1), .JAL (2017172,r 1)⟩,
   ⟨64, .base 0x06051263, .BTYPE (100,r 0,r 10,.BNE), .BTYPE (100,r 0,r 10,.BNE)⟩,
   ⟨68, .base 0x04013603, .LOAD (64,r 2,r 12,false,8), .LOAD (64,r 2,r 12,false,8)⟩,
   ⟨72, .base 0x04813583, .LOAD (72,r 2,r 11,false,8), .LOAD (72,r 2,r 11,false,8)⟩,
   ⟨76, .base 0x01063283, .LOAD (16,r 12,r 5,false,8), .LOAD (16,r 12,r 5,false,8)⟩,
   ⟨80, .base 0x00560633, .RTYPE (r 5,r 12,r 12,.ADD), .RTYPE (r 5,r 12,r 12,.ADD)⟩,
   ⟨84, .base 0xfc860613, .ITYPE (4040,r 12,r 12,.ADDI), .ITYPE (4040,r 12,r 12,.ADDI)⟩,
   ⟨88, .base 0x03813283, .LOAD (56,r 2,r 5,false,8), .LOAD (56,r 2,r 5,false,8)⟩,
   ⟨92, .base 0x0002b283, .LOAD (0,r 5,r 5,false,8), .LOAD (0,r 5,r 5,false,8)⟩,
   ⟨96, .base 0x0005b303, .LOAD (0,r 11,r 6,false,8), .LOAD (0,r 11,r 6,false,8)⟩,
   ⟨100, .base 0x02031313, .SHIFTIOP (32,r 6,r 6,.SLLI), .SHIFTIOP (32,r 6,r 6,.SLLI)⟩,
   ⟨104, .base 0x00530333, .RTYPE (r 5,r 6,r 6,.ADD), .RTYPE (r 5,r 6,r 6,.ADD)⟩,
   ⟨108, .base 0x00663823, .STORE (16,r 6,r 12,8), .STORE (16,r 6,r 12,8)⟩,
   ⟨112, .base 0x0105b383, .LOAD (16,r 11,r 7,false,8), .LOAD (16,r 11,r 7,false,8)⟩,
   ⟨116, .base 0x00763c23, .STORE (24,r 7,r 12,8), .STORE (24,r 7,r 12,8)⟩,
   ⟨120, .base 0x03000293, .ITYPE (48,r 0,r 5,.ADDI), .ITYPE (48,r 0,r 5,.ADDI)⟩,
   ⟨124, .base 0x00013023, .STORE (0,r 0,r 2,8), .STORE (0,r 0,r 2,8)⟩,
   ⟨128, .base 0x00513423, .STORE (8,r 5,r 2,8), .STORE (8,r 5,r 2,8)⟩,
   ⟨132, .base 0x00513823, .STORE (16,r 5,r 2,8), .STORE (16,r 5,r 2,8)⟩,
   ⟨136, .base 0x00013c23, .STORE (24,r 0,r 2,8), .STORE (24,r 0,r 2,8)⟩,
   ⟨140, .base 0x02013023, .STORE (32,r 0,r 2,8), .STORE (32,r 0,r 2,8)⟩,
   ⟨144, .base 0x02713423, .STORE (40,r 7,r 2,8), .STORE (40,r 7,r 2,8)⟩,
   ⟨148, .base 0x00010513, .ITYPE (0,r 2,r 10,.ADDI), .ITYPE (0,r 2,r 10,.ADDI)⟩,
   ⟨152, .base 0x01858593, .ITYPE (24,r 11,r 11,.ADDI), .ITYPE (24,r 11,r 11,.ADDI)⟩,
   ⟨156, .base 0x02060613, .ITYPE (32,r 12,r 12,.ADDI), .ITYPE (32,r 12,r 12,.ADDI)⟩,
   ⟨160, .base 0x9a0ec0ef, .JAL (2015648,r 1), .JAL (2015648,r 1)⟩,
   ⟨164, .base 0x03013503, .LOAD (48,r 2,r 10,false,8), .LOAD (48,r 2,r 10,false,8)⟩,
   ⟨168, .base 0x03813583, .LOAD (56,r 2,r 11,false,8), .LOAD (56,r 2,r 11,false,8)⟩,
   ⟨172, .base 0x04813603, .LOAD (72,r 2,r 12,false,8), .LOAD (72,r 2,r 12,false,8)⟩,
   ⟨176, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨180, .base 0x00563423, .STORE (8,r 5,r 12,8), .STORE (8,r 5,r 12,8)⟩,
   ⟨184, .base 0x04563823, .STORE (80,r 5,r 12,8), .STORE (80,r 5,r 12,8)⟩,
   ⟨188, .base 0x04563c23, .STORE (88,r 5,r 12,8), .STORE (88,r 5,r 12,8)⟩,
   ⟨192, .base 0x39853283, .LOAD (920,r 10,r 5,false,8), .LOAD (920,r 10,r 5,false,8)⟩,
   ⟨196, .base 0x3d853303, .LOAD (984,r 10,r 6,false,8), .LOAD (984,r 10,r 6,false,8)⟩,
   ⟨200, .base 0x02028c63, .BTYPE (56,r 0,r 5,.BEQ), .BTYPE (56,r 0,r 5,.BEQ)⟩,
   ⟨204, .base 0x02030a63, .BTYPE (52,r 0,r 6,.BEQ), .BTYPE (52,r 0,r 6,.BEQ)⟩,
   ⟨208, .base 0x0085b283, .LOAD (8,r 11,r 5,false,8), .LOAD (8,r 11,r 5,false,8)⟩,
   ⟨212, .base 0x006282b3, .RTYPE (r 6,r 5,r 5,.ADD), .RTYPE (r 6,r 5,r 5,.ADD)⟩,
   ⟨216, .base 0x08563c23, .STORE (152,r 5,r 12,8), .STORE (152,r 5,r 12,8)⟩,
   ⟨220, .base 0x00063283, .LOAD (0,r 12,r 5,false,8), .LOAD (0,r 12,r 5,false,8)⟩,
   ⟨224, .base 0x00128293, .ITYPE (1,r 5,r 5,.ADDI), .ITYPE (1,r 5,r 5,.ADDI)⟩,
   ⟨228, .base 0x02029293, .SHIFTIOP (32,r 5,r 5,.SLLI), .SHIFTIOP (32,r 5,r 5,.SLLI)⟩,
   ⟨232, .base 0x0202d293, .SHIFTIOP (32,r 5,r 5,.SRLI), .SHIFTIOP (32,r 5,r 5,.SRLI)⟩,
   ⟨236, .base 0x00200313, .ITYPE (2,r 0,r 6,.ADDI), .ITYPE (2,r 0,r 6,.ADDI)⟩,
   ⟨240, .base 0x02031313, .SHIFTIOP (32,r 6,r 6,.SLLI), .SHIFTIOP (32,r 6,r 6,.SLLI)⟩,
   ⟨244, .base 0x006282b3, .RTYPE (r 6,r 5,r 5,.ADD), .RTYPE (r 6,r 5,r 5,.ADD)⟩,
   ⟨248, .base 0x00563023, .STORE (0,r 5,r 12,8), .STORE (0,r 5,r 12,8)⟩,
   ⟨252, .base 0x0200006f, .JAL (32,r 0), .JAL (32,r 0)⟩,
   ⟨256, .base 0x0105b283, .LOAD (16,r 11,r 5,false,8), .LOAD (16,r 11,r 5,false,8)⟩,
   ⟨260, .base 0x00329293, .SHIFTIOP (3,r 5,r 5,.SLLI), .SHIFTIOP (3,r 5,r 5,.SLLI)⟩,
   ⟨264, .base 0x00513023, .STORE (0,r 5,r 2,8), .STORE (0,r 5,r 2,8)⟩,
   ⟨268, .base 0x0185b283, .LOAD (24,r 11,r 5,false,8), .LOAD (24,r 11,r 5,false,8)⟩,
   ⟨272, .base 0x005505b3, .RTYPE (r 5,r 10,r 11,.ADD), .RTYPE (r 5,r 10,r 11,.ADD)⟩,
   ⟨276, .base 0x00010513, .ITYPE (0,r 2,r 10,.ADDI), .ITYPE (0,r 2,r 10,.ADDI)⟩,
   ⟨280, .base 0xcb9f10ef, .JAL (2038968,r 1), .JAL (2038968,r 1)⟩,
   ⟨284, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨288, .base 0x05813083, .LOAD (88,r 2,r 1,false,8), .LOAD (88,r 2,r 1,false,8)⟩,
   ⟨292, .base 0x06010113, .ITYPE (96,r 2,r 2,.ADDI), .ITYPE (96,r 2,r 2,.ADDI)⟩,
   ⟨296, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xfa010113,0x04113c23,0x02a13823,0x02b13c23,0x04c13023,0x0285b283,0x005502b3,0x04513423,0xff0f60ef,0x05000293,0x00513023,0x00800293,0x00513423,0x04013503,0x00010593,0xf94ec0ef,0x06051263,0x04013603,0x04813583,0x01063283,0x00560633,0xfc860613,0x03813283,0x0002b283,0x0005b303,0x02031313,0x00530333,0x00663823,0x0105b383,0x00763c23,0x03000293,0x00013023,0x00513423,0x00513823,0x00013c23,0x02013023,0x02713423,0x00010513,0x01858593,0x02060613,0x9a0ec0ef,0x03013503,0x03813583,0x04813603,0xfff00293,0x00563423,0x04563823,0x04563c23,0x39853283,0x3d853303,0x02028c63,0x02030a63,0x0085b283,0x006282b3,0x08563c23,0x00063283,0x00128293,0x02029293,0x0202d293,0x00200313,0x02031313,0x006282b3,0x00563023,0x0200006f,0x0105b283,0x00329293,0x00513023,0x0185b283,0x005505b3,0x00010513,0xcb9f10ef,0x00000513,0x05813083,0x06010113,0x00008067]

def image : List (BitVec 8) :=
  words.flatMap (fun w => (YamuxHeader.RISCV64.Encoding.base w).bytes)

theorem imagePartition : sites.flatMap (·.encoding.bytes) = image := by
  decide +kernel

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .CSRReg (1, source, .Regidx 0, .CSRRS) => Libp2p.RISCV64.FFlags.csrSetFFlags source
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

def executableExtent : Nat := 300

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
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

def siteAt (index : Fin 75) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 75) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 75) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 75) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 75) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.PeerDown.RISCV64
