import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.CtlPrune

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf8010113, .ITYPE (3968,r 2,r 2,.ADDI), .ITYPE (3968,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨16, .base 0x02d13023, .STORE (32,r 13,r 2,8), .STORE (32,r 13,r 2,8)⟩,
   ⟨20, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨24, .base 0x00e50733, .RTYPE (r 14,r 10,r 14,.ADD), .RTYPE (r 14,r 10,r 14,.ADD)⟩,
   ⟨28, .base 0x02e13423, .STORE (40,r 14,r 2,8), .STORE (40,r 14,r 2,8)⟩,
   ⟨32, .base 0x0085b783, .LOAD (8,r 11,r 15,false,8), .LOAD (8,r 11,r 15,false,8)⟩,
   ⟨36, .base 0x02f13823, .STORE (48,r 15,r 2,8), .STORE (48,r 15,r 2,8)⟩,
   ⟨40, .base 0x02013c23, .STORE (56,r 0,r 2,8), .STORE (56,r 0,r 2,8)⟩,
   ⟨44, .base 0xfff00813, .ITYPE (4095,r 0,r 16,.ADDI), .ITYPE (4095,r 0,r 16,.ADDI)⟩,
   ⟨48, .base 0x05013023, .STORE (64,r 16,r 2,8), .STORE (64,r 16,r 2,8)⟩,
   ⟨52, .base 0x0185b803, .LOAD (24,r 11,r 16,false,8), .LOAD (24,r 11,r 16,false,8)⟩,
   ⟨56, .base 0x05013423, .STORE (72,r 16,r 2,8), .STORE (72,r 16,r 2,8)⟩,
   ⟨60, .base 0x02813703, .LOAD (40,r 2,r 14,false,8), .LOAD (40,r 2,r 14,false,8)⟩,
   ⟨64, .base 0x03013783, .LOAD (48,r 2,r 15,false,8), .LOAD (48,r 2,r 15,false,8)⟩,
   ⟨68, .base 0xff877513, .ITYPE (4088,r 14,r 10,.ANDI), .ITYPE (4088,r 14,r 10,.ANDI)⟩,
   ⟨72, .base 0x00777813, .ITYPE (7,r 14,r 16,.ANDI), .ITYPE (7,r 14,r 16,.ANDI)⟩,
   ⟨76, .base 0x05013823, .STORE (80,r 16,r 2,8), .STORE (80,r 16,r 2,8)⟩,
   ⟨80, .base 0x04f13c23, .STORE (88,r 15,r 2,8), .STORE (88,r 15,r 2,8)⟩,
   ⟨84, .base 0x05010593, .ITYPE (80,r 2,r 11,.ADDI), .ITYPE (80,r 2,r 11,.ADDI)⟩,
   ⟨88, .base 0x979f60ef, .JAL (2058616,r 1), .JAL (2058616,r 1)⟩,
   ⟨92, .base 0x05013703, .LOAD (80,r 2,r 14,false,8), .LOAD (80,r 2,r 14,false,8)⟩,
   ⟨96, .base 0x00100793, .ITYPE (1,r 0,r 15,.ADDI), .ITYPE (1,r 0,r 15,.ADDI)⟩,
   ⟨100, .base 0x06f71e63, .BTYPE (124,r 15,r 14,.BNE), .BTYPE (124,r 15,r 14,.BNE)⟩,
   ⟨104, .base 0x02813703, .LOAD (40,r 2,r 14,false,8), .LOAD (40,r 2,r 14,false,8)⟩,
   ⟨108, .base 0x03013783, .LOAD (48,r 2,r 15,false,8), .LOAD (48,r 2,r 15,false,8)⟩,
   ⟨112, .base 0x07813803, .LOAD (120,r 2,r 16,false,8), .LOAD (120,r 2,r 16,false,8)⟩,
   ⟨116, .base 0x010708b3, .RTYPE (r 16,r 14,r 17,.ADD), .RTYPE (r 16,r 14,r 17,.ADD)⟩,
   ⟨120, .base 0x03113423, .STORE (40,r 17,r 2,8), .STORE (40,r 17,r 2,8)⟩,
   ⟨124, .base 0x410787b3, .RTYPE (r 16,r 15,r 15,.SUB), .RTYPE (r 16,r 15,r 15,.SUB)⟩,
   ⟨128, .base 0x02f13823, .STORE (48,r 15,r 2,8), .STORE (48,r 15,r 2,8)⟩,
   ⟨132, .base 0x05813783, .LOAD (88,r 2,r 15,false,8), .LOAD (88,r 2,r 15,false,8)⟩,
   ⟨136, .base 0x06013803, .LOAD (96,r 2,r 16,false,8), .LOAD (96,r 2,r 16,false,8)⟩,
   ⟨140, .base 0x06813883, .LOAD (104,r 2,r 17,false,8), .LOAD (104,r 2,r 17,false,8)⟩,
   ⟨144, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨148, .base 0x02579063, .BTYPE (32,r 5,r 15,.BNE), .BTYPE (32,r 5,r 15,.BNE)⟩,
   ⟨152, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨156, .base 0xfa5810e3, .BTYPE (8096,r 5,r 16,.BNE), .BTYPE (8096,r 5,r 16,.BNE)⟩,
   ⟨160, .base 0x011708b3, .RTYPE (r 17,r 14,r 17,.ADD), .RTYPE (r 17,r 14,r 17,.ADD)⟩,
   ⟨164, .base 0x03113c23, .STORE (56,r 17,r 2,8), .STORE (56,r 17,r 2,8)⟩,
   ⟨168, .base 0x07013883, .LOAD (112,r 2,r 17,false,8), .LOAD (112,r 2,r 17,false,8)⟩,
   ⟨172, .base 0x05113023, .STORE (64,r 17,r 2,8), .STORE (64,r 17,r 2,8)⟩,
   ⟨176, .base 0xf8dff06f, .JAL (2097036,r 0), .JAL (2097036,r 0)⟩,
   ⟨180, .base 0x00300293, .ITYPE (3,r 0,r 5,.ADDI), .ITYPE (3,r 0,r 5,.ADDI)⟩,
   ⟨184, .base 0xf85792e3, .BTYPE (8068,r 5,r 15,.BNE), .BTYPE (8068,r 5,r 15,.BNE)⟩,
   ⟨188, .base 0xf80810e3, .BTYPE (8064,r 0,r 16,.BNE), .BTYPE (8064,r 0,r 16,.BNE)⟩,
   ⟨192, .base 0x54600293, .ITYPE (1350,r 0,r 5,.ADDI), .ITYPE (1350,r 0,r 5,.ADDI)⟩,
   ⟨196, .base 0x00629293, .SHIFTIOP (6,r 5,r 5,.SLLI), .SHIFTIOP (6,r 5,r 5,.SLLI)⟩,
   ⟨200, .base 0x0058e463, .BTYPE (8,r 5,r 17,.BLTU), .BTYPE (8,r 5,r 17,.BLTU)⟩,
   ⟨204, .base 0x00028893, .ITYPE (0,r 5,r 17,.ADDI), .ITYPE (0,r 5,r 17,.ADDI)⟩,
   ⟨208, .base 0x3e800293, .ITYPE (1000,r 0,r 5,.ADDI), .ITYPE (1000,r 0,r 5,.ADDI)⟩,
   ⟨212, .base 0x025888b3, .MUL (r 5,r 17,r 17,⟨.Low,.Signed,.Signed⟩), .MUL (r 5,r 17,r 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨216, .base 0x05113423, .STORE (72,r 17,r 2,8), .STORE (72,r 17,r 2,8)⟩,
   ⟨220, .base 0xf61ff06f, .JAL (2096992,r 0), .JAL (2096992,r 0)⟩,
   ⟨224, .base 0x04013703, .LOAD (64,r 2,r 14,false,8), .LOAD (64,r 2,r 14,false,8)⟩,
   ⟨228, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨232, .base 0x0a577263, .BTYPE (164,r 5,r 14,.BGEU), .BTYPE (164,r 5,r 14,.BGEU)⟩,
   ⟨236, .base 0x03813783, .LOAD (56,r 2,r 15,false,8), .LOAD (56,r 2,r 15,false,8)⟩,
   ⟨240, .base 0x01013803, .LOAD (16,r 2,r 16,false,8), .LOAD (16,r 2,r 16,false,8)⟩,
   ⟨244, .base 0x01083803, .LOAD (16,r 16,r 16,false,8), .LOAD (16,r 16,r 16,false,8)⟩,
   ⟨248, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨252, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨256, .base 0x08080663, .BTYPE (140,r 0,r 16,.BEQ), .BTYPE (140,r 0,r 16,.BEQ)⟩,
   ⟨260, .base 0x0005b883, .LOAD (0,r 11,r 17,false,8), .LOAD (0,r 11,r 17,false,8)⟩,
   ⟨264, .base 0x02088a63, .BTYPE (52,r 0,r 17,.BEQ), .BTYPE (52,r 0,r 17,.BEQ)⟩,
   ⟨268, .base 0x0105b883, .LOAD (16,r 11,r 17,false,8), .LOAD (16,r 11,r 17,false,8)⟩,
   ⟨272, .base 0x02e89663, .BTYPE (44,r 14,r 17,.BNE), .BTYPE (44,r 14,r 17,.BNE)⟩,
   ⟨276, .base 0x02058613, .ITYPE (32,r 11,r 12,.ADDI), .ITYPE (32,r 11,r 12,.ADDI)⟩,
   ⟨280, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨284, .base 0x02e68863, .BTYPE (48,r 14,r 13,.BEQ), .BTYPE (48,r 14,r 13,.BEQ)⟩,
   ⟨288, .base 0x00d788b3, .RTYPE (r 13,r 15,r 17,.ADD), .RTYPE (r 13,r 15,r 17,.ADD)⟩,
   ⟨292, .base 0x0008c883, .LOAD (0,r 17,r 17,true,1), .LOAD (0,r 17,r 17,true,1)⟩,
   ⟨296, .base 0x00d602b3, .RTYPE (r 13,r 12,r 5,.ADD), .RTYPE (r 13,r 12,r 5,.ADD)⟩,
   ⟨300, .base 0x0002c283, .LOAD (0,r 5,r 5,true,1), .LOAD (0,r 5,r 5,true,1)⟩,
   ⟨304, .base 0x00589663, .BTYPE (12,r 5,r 17,.BNE), .BTYPE (12,r 5,r 17,.BNE)⟩,
   ⟨308, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨312, .base 0xfe5ff06f, .JAL (2097124,r 0), .JAL (2097124,r 0)⟩,
   ⟨316, .base 0x04050513, .ITYPE (64,r 10,r 10,.ADDI), .ITYPE (64,r 10,r 10,.ADDI)⟩,
   ⟨320, .base 0x1c858593, .ITYPE (456,r 11,r 11,.ADDI), .ITYPE (456,r 11,r 11,.ADDI)⟩,
   ⟨324, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨328, .base 0xfb9ff06f, .JAL (2097080,r 0), .JAL (2097080,r 0)⟩,
   ⟨332, .base 0x02a13023, .STORE (32,r 10,r 2,8), .STORE (32,r 10,r 2,8)⟩,
   ⟨336, .base 0x00053703, .LOAD (0,r 10,r 14,false,8), .LOAD (0,r 10,r 14,false,8)⟩,
   ⟨340, .base 0x00277713, .ITYPE (2,r 14,r 14,.ANDI), .ITYPE (2,r 14,r 14,.ANDI)⟩,
   ⟨344, .base 0x00070a63, .BTYPE (20,r 0,r 14,.BEQ), .BTYPE (20,r 0,r 14,.BEQ)⟩,
   ⟨348, .base 0x01013603, .LOAD (16,r 2,r 12,false,8), .LOAD (16,r 2,r 12,false,8)⟩,
   ⟨352, .base 0x02060613, .ITYPE (32,r 12,r 12,.ADDI), .ITYPE (32,r 12,r 12,.ADDI)⟩,
   ⟨356, .base 0x00860693, .ITYPE (8,r 12,r 13,.ADDI), .ITYPE (8,r 12,r 13,.ADDI)⟩,
   ⟨360, .base 0xbf9f20ef, .JAL (2042872,r 1), .JAL (2042872,r 1)⟩,
   ⟨364, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨368, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨372, .base 0x0205b583, .LOAD (32,r 11,r 11,false,8), .LOAD (32,r 11,r 11,false,8)⟩,
   ⟨376, .base 0x04813603, .LOAD (72,r 2,r 12,false,8), .LOAD (72,r 2,r 12,false,8)⟩,
   ⟨380, .base 0x00c585b3, .RTYPE (r 12,r 11,r 11,.ADD), .RTYPE (r 12,r 11,r 11,.ADD)⟩,
   ⟨384, .base 0x01053603, .LOAD (16,r 10,r 12,false,8), .LOAD (16,r 10,r 12,false,8)⟩,
   ⟨388, .base 0x00b67463, .BTYPE (8,r 11,r 12,.BGEU), .BTYPE (8,r 11,r 12,.BGEU)⟩,
   ⟨392, .base 0x00b53823, .STORE (16,r 11,r 10,8), .STORE (16,r 11,r 10,8)⟩,
   ⟨396, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨400, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨404, .base 0x08010113, .ITYPE (128,r 2,r 2,.ADDI), .ITYPE (128,r 2,r 2,.ADDI)⟩,
   ⟨408, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xf8010113,0x00113423,0x00b13823,0x00c13c23,0x02d13023,0x0005b703,0x00e50733,0x02e13423,0x0085b783,0x02f13823,0x02013c23,0xfff00813,0x05013023,0x0185b803,0x05013423,0x02813703,0x03013783,0xff877513,0x00777813,0x05013823,0x04f13c23,0x05010593,0x979f60ef,0x05013703,0x00100793,0x06f71e63,0x02813703,0x03013783,0x07813803,0x010708b3,0x03113423,0x410787b3,0x02f13823,0x05813783,0x06013803,0x06813883,0x00100293,0x02579063,0x00200293,0xfa5810e3,0x011708b3,0x03113c23,0x07013883,0x05113023,0xf8dff06f,0x00300293,0xf85792e3,0xf80810e3,0x54600293,0x00629293,0x0058e463,0x00028893,0x3e800293,0x025888b3,0x05113423,0xf61ff06f,0x04013703,0x10100293,0x0a577263,0x03813783,0x01013803,0x01083803,0x01813583,0x02013503,0x08080663,0x0005b883,0x02088a63,0x0105b883,0x02e89663,0x02058613,0x00000693,0x02e68863,0x00d788b3,0x0008c883,0x00d602b3,0x0002c283,0x00589663,0x00168693,0xfe5ff06f,0x04050513,0x1c858593,0xfff80813,0xfb9ff06f,0x02a13023,0x00053703,0x00277713,0x00070a63,0x01013603,0x02060613,0x00860693,0xbf9f20ef,0x02013503,0x01013583,0x0205b583,0x04813603,0x00c585b3,0x01053603,0x00b67463,0x00b53823,0x00000513,0x00813083,0x08010113,0x00008067]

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

def executableExtent : Nat := 412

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

def siteAt (index : Fin 103) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 103) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 103) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 103) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 103) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.CtlPrune.RISCV64
