import Requirements.PeerRISCV64Equal
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnOpenStream

noncomputable section

namespace Libp2p.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf8010113, .ITYPE (3968,r 2,r 2,.ADDI), .ITYPE (3968,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨20, .base 0x00600693, .ITYPE (6,r 0,r 13,.ADDI), .ITYPE (6,r 0,r 13,.ADDI)⟩,
   ⟨24, .base 0x02d13423, .STORE (40,r 13,r 2,8), .STORE (40,r 13,r 2,8)⟩,
   ⟨28, .base 0x01058593, .ITYPE (16,r 11,r 11,.ADDI), .ITYPE (16,r 11,r 11,.ADDI)⟩,
   ⟨32, .base 0x04810613, .ITYPE (72,r 2,r 12,.ADDI), .ITYPE (72,r 2,r 12,.ADDI)⟩,
   ⟨36, .base 0x83cee0ef, .JAL (2023484,r 1), .JAL (2023484,r 1)⟩,
   ⟨40, .base 0x04813703, .LOAD (72,r 2,r 14,false,8), .LOAD (72,r 2,r 14,false,8)⟩,
   ⟨44, .base 0x0e070263, .BTYPE (228,r 0,r 14,.BEQ), .BTYPE (228,r 0,r 14,.BEQ)⟩,
   ⟨48, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨52, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨56, .base 0x00873783, .LOAD (8,r 14,r 15,false,8), .LOAD (8,r 14,r 15,false,8)⟩,
   ⟨60, .base 0x69000813, .ITYPE (1680,r 0,r 16,.ADDI), .ITYPE (1680,r 0,r 16,.ADDI)⟩,
   ⟨64, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨68, .base 0x51053703, .LOAD (1296,r 10,r 14,false,8), .LOAD (1296,r 10,r 14,false,8)⟩,
   ⟨72, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨76, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨80, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨84, .base 0x00073783, .LOAD (0,r 14,r 15,false,8), .LOAD (0,r 14,r 15,false,8)⟩,
   ⟨88, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨92, .base 0x00600813, .ITYPE (6,r 0,r 16,.ADDI), .ITYPE (6,r 0,r 16,.ADDI)⟩,
   ⟨96, .base 0x0b079863, .BTYPE (176,r 16,r 15,.BNE), .BTYPE (176,r 16,r 15,.BNE)⟩,
   ⟨100, .base 0x00400693, .ITYPE (4,r 0,r 13,.ADDI), .ITYPE (4,r 0,r 13,.ADDI)⟩,
   ⟨104, .base 0x02d13423, .STORE (40,r 13,r 2,8), .STORE (40,r 13,r 2,8)⟩,
   ⟨108, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨112, .base 0x0205b783, .LOAD (32,r 11,r 15,false,8), .LOAD (32,r 11,r 15,false,8)⟩,
   ⟨116, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨120, .base 0x08800813, .ITYPE (136,r 0,r 16,.ADDI), .ITYPE (136,r 0,r 16,.ADDI)⟩,
   ⟨124, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨128, .base 0x04f13823, .STORE (80,r 15,r 2,8), .STORE (80,r 15,r 2,8)⟩,
   ⟨132, .base 0x05010593, .ITYPE (80,r 2,r 11,.ADDI), .ITYPE (80,r 2,r 11,.ADDI)⟩,
   ⟨136, .base 0x03810613, .ITYPE (56,r 2,r 12,.ADDI), .ITYPE (56,r 2,r 12,.ADDI)⟩,
   ⟨140, .base 0xd65ff0ef, .JAL (2096484,r 1), .JAL (2096484,r 1)⟩,
   ⟨144, .base 0x03813603, .LOAD (56,r 2,r 12,false,8), .LOAD (56,r 2,r 12,false,8)⟩,
   ⟨148, .base 0x06060e63, .BTYPE (124,r 0,r 12,.BEQ), .BTYPE (124,r 0,r 12,.BEQ)⟩,
   ⟨152, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨156, .base 0x00a60633, .RTYPE (r 10,r 12,r 12,.ADD), .RTYPE (r 10,r 12,r 12,.ADD)⟩,
   ⟨160, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨164, .base 0x02858593, .ITYPE (40,r 11,r 11,.ADDI), .ITYPE (40,r 11,r 11,.ADDI)⟩,
   ⟨168, .base 0x05013783, .LOAD (80,r 2,r 15,false,8), .LOAD (80,r 2,r 15,false,8)⟩,
   ⟨172, .base 0x04f13c23, .STORE (88,r 15,r 2,8), .STORE (88,r 15,r 2,8)⟩,
   ⟨176, .base 0x06f13823, .STORE (112,r 15,r 2,8), .STORE (112,r 15,r 2,8)⟩,
   ⟨180, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨184, .base 0x04d13423, .STORE (72,r 13,r 2,8), .STORE (72,r 13,r 2,8)⟩,
   ⟨188, .base 0x06d13023, .STORE (96,r 13,r 2,8), .STORE (96,r 13,r 2,8)⟩,
   ⟨192, .base 0x06d13423, .STORE (104,r 13,r 2,8), .STORE (104,r 13,r 2,8)⟩,
   ⟨196, .base 0x04810513, .ITYPE (72,r 2,r 10,.ADDI), .ITYPE (72,r 2,r 10,.ADDI)⟩,
   ⟨200, .base 0x869ed0ef, .JAL (2021480,r 1), .JAL (2021480,r 1)⟩,
   ⟨204, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨208, .base 0x04e13423, .STORE (72,r 14,r 2,8), .STORE (72,r 14,r 2,8)⟩,
   ⟨212, .base 0x00300693, .ITYPE (3,r 0,r 13,.ADDI), .ITYPE (3,r 0,r 13,.ADDI)⟩,
   ⟨216, .base 0x04d13823, .STORE (80,r 13,r 2,8), .STORE (80,r 13,r 2,8)⟩,
   ⟨220, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨224, .base 0x0185b683, .LOAD (24,r 11,r 13,false,8), .LOAD (24,r 11,r 13,false,8)⟩,
   ⟨228, .base 0x04d13c23, .STORE (88,r 13,r 2,8), .STORE (88,r 13,r 2,8)⟩,
   ⟨232, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨236, .base 0x06e13023, .STORE (96,r 14,r 2,8), .STORE (96,r 14,r 2,8)⟩,
   ⟨240, .base 0x04013703, .LOAD (64,r 2,r 14,false,8), .LOAD (64,r 2,r 14,false,8)⟩,
   ⟨244, .base 0x06e13423, .STORE (104,r 14,r 2,8), .STORE (104,r 14,r 2,8)⟩,
   ⟨248, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨252, .base 0x04810593, .ITYPE (72,r 2,r 11,.ADDI), .ITYPE (72,r 2,r 11,.ADDI)⟩,
   ⟨256, .base 0x07010613, .ITYPE (112,r 2,r 12,.ADDI), .ITYPE (112,r 2,r 12,.ADDI)⟩,
   ⟨260, .base 0x42c010ef, .JAL (5164,r 1), .JAL (5164,r 1)⟩,
   ⟨264, .base 0x07013683, .LOAD (112,r 2,r 13,false,8), .LOAD (112,r 2,r 13,false,8)⟩,
   ⟨268, .base 0x04069863, .BTYPE (80,r 0,r 13,.BNE), .BTYPE (80,r 0,r 13,.BNE)⟩,
   ⟨272, .base 0x02000693, .ITYPE (32,r 0,r 13,.ADDI), .ITYPE (32,r 0,r 13,.ADDI)⟩,
   ⟨276, .base 0x04d13423, .STORE (72,r 13,r 2,8), .STORE (72,r 13,r 2,8)⟩,
   ⟨280, .base 0x00c00693, .ITYPE (12,r 0,r 13,.ADDI), .ITYPE (12,r 0,r 13,.ADDI)⟩,
   ⟨284, .base 0x04d13823, .STORE (80,r 13,r 2,8), .STORE (80,r 13,r 2,8)⟩,
   ⟨288, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨292, .base 0x04810593, .ITYPE (72,r 2,r 11,.ADDI), .ITYPE (72,r 2,r 11,.ADDI)⟩,
   ⟨296, .base 0xd99ed0ef, .JAL (2022808,r 1), .JAL (2022808,r 1)⟩,
   ⟨300, .base 0x02051863, .BTYPE (48,r 0,r 10,.BNE), .BTYPE (48,r 0,r 10,.BNE)⟩,
   ⟨304, .base 0x02013703, .LOAD (32,r 2,r 14,false,8), .LOAD (32,r 2,r 14,false,8)⟩,
   ⟨308, .base 0x00873783, .LOAD (8,r 14,r 15,false,8), .LOAD (8,r 14,r 15,false,8)⟩,
   ⟨312, .base 0x01073803, .LOAD (16,r 14,r 16,false,8), .LOAD (16,r 14,r 16,false,8)⟩,
   ⟨316, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨320, .base 0x01070733, .RTYPE (r 16,r 14,r 14,.ADD), .RTYPE (r 16,r 14,r 14,.ADD)⟩,
   ⟨324, .base 0xfe070713, .ITYPE (4064,r 14,r 14,.ADDI), .ITYPE (4064,r 14,r 14,.ADDI)⟩,
   ⟨328, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨332, .base 0x0185b683, .LOAD (24,r 11,r 13,false,8), .LOAD (24,r 11,r 13,false,8)⟩,
   ⟨336, .base 0x00d73823, .STORE (16,r 13,r 14,8), .STORE (16,r 13,r 14,8)⟩,
   ⟨340, .base 0x02813683, .LOAD (40,r 2,r 13,false,8), .LOAD (40,r 2,r 13,false,8)⟩,
   ⟨344, .base 0x00d73c23, .STORE (24,r 13,r 14,8), .STORE (24,r 13,r 14,8)⟩,
   ⟨348, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨352, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨356, .base 0x08010113, .ITYPE (128,r 2,r 2,.ADDI), .ITYPE (128,r 2,r 2,.ADDI)⟩,
   ⟨360, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 364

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

def siteAt (index : Fin 91) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 91) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 91) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 91) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 91) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

@[reducible] def peerPlacement : Peer.RISCV64.Placement := ⟨-0xb0, by decide +kernel⟩

end Libp2p.OnOpenStream.RISCV64
