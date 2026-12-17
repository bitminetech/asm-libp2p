import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.CtlIdontwant

noncomputable section

namespace Libp2p.CtlIdontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0105b803, .LOAD (16,r 11,r 16,false,8), .LOAD (16,r 11,r 16,false,8)⟩,
   ⟨4, .base 0x1c080a63, .BTYPE (468,r 0,r 16,.BEQ), .BTYPE (468,r 0,r 16,.BEQ)⟩,
   ⟨8, .base 0x0385b803, .LOAD (56,r 11,r 16,false,8), .LOAD (56,r 11,r 16,false,8)⟩,
   ⟨12, .base 0x0185b883, .LOAD (24,r 11,r 17,false,8), .LOAD (24,r 11,r 17,false,8)⟩,
   ⟨16, .base 0x1d187463, .BTYPE (456,r 17,r 16,.BGEU), .BTYPE (456,r 17,r 16,.BGEU)⟩,
   ⟨20, .base 0x00180813, .ITYPE (1,r 16,r 16,.ADDI), .ITYPE (1,r 16,r 16,.ADDI)⟩,
   ⟨24, .base 0x0305bc23, .STORE (56,r 16,r 11,8), .STORE (56,r 16,r 11,8)⟩,
   ⟨28, .base 0x0205b803, .LOAD (32,r 11,r 16,false,8), .LOAD (32,r 11,r 16,false,8)⟩,
   ⟨32, .base 0x1a080c63, .BTYPE (440,r 0,r 16,.BEQ), .BTYPE (440,r 0,r 16,.BEQ)⟩,
   ⟨36, .base 0x0005b803, .LOAD (0,r 11,r 16,false,8), .LOAD (0,r 11,r 16,false,8)⟩,
   ⟨40, .base 0x01050533, .RTYPE (r 16,r 10,r 10,.ADD), .RTYPE (r 16,r 10,r 10,.ADD)⟩,
   ⟨44, .base 0x0085be03, .LOAD (8,r 11,r 28,false,8), .LOAD (8,r 11,r 28,false,8)⟩,
   ⟨48, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨52, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨56, .base 0x100e0063, .BTYPE (256,r 0,r 28,.BEQ), .BTYPE (256,r 0,r 28,.BEQ)⟩,
   ⟨60, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨64, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨68, .base 0x0fc6f663, .BTYPE (236,r 28,r 13,.BGEU), .BTYPE (236,r 28,r 13,.BGEU)⟩,
   ⟨72, .base 0x00d502b3, .RTYPE (r 13,r 10,r 5,.ADD), .RTYPE (r 13,r 10,r 5,.ADD)⟩,
   ⟨76, .base 0x0002c803, .LOAD (0,r 5,r 16,true,1), .LOAD (0,r 5,r 16,true,1)⟩,
   ⟨80, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨84, .base 0x03f00293, .ITYPE (63,r 0,r 5,.ADDI), .ITYPE (63,r 0,r 5,.ADDI)⟩,
   ⟨88, .base 0x02570263, .BTYPE (36,r 5,r 14,.BEQ), .BTYPE (36,r 5,r 14,.BEQ)⟩,
   ⟨92, .base 0x00080893, .ITYPE (0,r 16,r 17,.ADDI), .ITYPE (0,r 16,r 17,.ADDI)⟩,
   ⟨96, .base 0x07f8f893, .ITYPE (127,r 17,r 17,.ANDI), .ITYPE (127,r 17,r 17,.ANDI)⟩,
   ⟨100, .base 0x00e898b3, .RTYPE (r 14,r 17,r 17,.SLL), .RTYPE (r 14,r 17,r 17,.SLL)⟩,
   ⟨104, .base 0x011787b3, .RTYPE (r 17,r 15,r 15,.ADD), .RTYPE (r 17,r 15,r 15,.ADD)⟩,
   ⟨108, .base 0x08000293, .ITYPE (128,r 0,r 5,.ADDI), .ITYPE (128,r 0,r 5,.ADDI)⟩,
   ⟨112, .base 0x00586863, .BTYPE (16,r 5,r 16,.BLTU), .BTYPE (16,r 5,r 16,.BLTU)⟩,
   ⟨116, .base 0x00770713, .ITYPE (7,r 14,r 14,.ADDI), .ITYPE (7,r 14,r 14,.ADDI)⟩,
   ⟨120, .base 0xfcdff06f, .JAL (2097100,r 0), .JAL (2097100,r 0)⟩,
   ⟨124, .base 0x0a081a63, .BTYPE (180,r 0,r 16,.BNE), .BTYPE (180,r 0,r 16,.BNE)⟩,
   ⟨128, .base 0x080e9063, .BTYPE (128,r 0,r 29,.BNE), .BTYPE (128,r 0,r 29,.BNE)⟩,
   ⟨132, .base 0x00800293, .ITYPE (8,r 0,r 5,.ADDI), .ITYPE (8,r 0,r 5,.ADDI)⟩,
   ⟨136, .base 0x0a57e463, .BTYPE (168,r 5,r 15,.BLTU), .BTYPE (168,r 5,r 15,.BLTU)⟩,
   ⟨140, .base 0x00078e93, .ITYPE (0,r 15,r 29,.ADDI), .ITYPE (0,r 15,r 29,.ADDI)⟩,
   ⟨144, .base 0x00078813, .ITYPE (0,r 15,r 16,.ADDI), .ITYPE (0,r 15,r 16,.ADDI)⟩,
   ⟨148, .base 0x00787813, .ITYPE (7,r 16,r 16,.ANDI), .ITYPE (7,r 16,r 16,.ANDI)⟩,
   ⟨152, .base 0xfa0802e3, .BTYPE (8100,r 0,r 16,.BEQ), .BTYPE (8100,r 0,r 16,.BEQ)⟩,
   ⟨156, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨160, .base 0xf8580ee3, .BTYPE (8092,r 5,r 16,.BEQ), .BTYPE (8092,r 5,r 16,.BEQ)⟩,
   ⟨164, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨168, .base 0x02580063, .BTYPE (32,r 5,r 16,.BEQ), .BTYPE (32,r 5,r 16,.BEQ)⟩,
   ⟨172, .base 0x00500293, .ITYPE (5,r 0,r 5,.ADDI), .ITYPE (5,r 0,r 5,.ADDI)⟩,
   ⟨176, .base 0x08581063, .BTYPE (128,r 5,r 16,.BNE), .BTYPE (128,r 5,r 16,.BNE)⟩,
   ⟨180, .base 0x40de0e33, .RTYPE (r 13,r 28,r 28,.SUB), .RTYPE (r 13,r 28,r 28,.SUB)⟩,
   ⟨184, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨188, .base 0x065e6a63, .BTYPE (116,r 5,r 28,.BLTU), .BTYPE (116,r 5,r 28,.BLTU)⟩,
   ⟨192, .base 0x02000e13, .ITYPE (32,r 0,r 28,.ADDI), .ITYPE (32,r 0,r 28,.ADDI)⟩,
   ⟨196, .base 0x0140006f, .JAL (20,r 0), .JAL (20,r 0)⟩,
   ⟨200, .base 0x40de0e33, .RTYPE (r 13,r 28,r 28,.SUB), .RTYPE (r 13,r 28,r 28,.SUB)⟩,
   ⟨204, .base 0x00800293, .ITYPE (8,r 0,r 5,.ADDI), .ITYPE (8,r 0,r 5,.ADDI)⟩,
   ⟨208, .base 0x065e6063, .BTYPE (96,r 5,r 28,.BLTU), .BTYPE (96,r 5,r 28,.BLTU)⟩,
   ⟨212, .base 0x04000e13, .ITYPE (64,r 0,r 28,.ADDI), .ITYPE (64,r 0,r 28,.ADDI)⟩,
   ⟨216, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨220, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨224, .base 0x00d502b3, .RTYPE (r 13,r 10,r 5,.ADD), .RTYPE (r 13,r 10,r 5,.ADD)⟩,
   ⟨228, .base 0x0002c803, .LOAD (0,r 5,r 16,true,1), .LOAD (0,r 5,r 16,true,1)⟩,
   ⟨232, .base 0x00e81833, .RTYPE (r 14,r 16,r 16,.SLL), .RTYPE (r 14,r 16,r 16,.SLL)⟩,
   ⟨236, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨240, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨244, .base 0x00870713, .ITYPE (8,r 14,r 14,.ADDI), .ITYPE (8,r 14,r 14,.ADDI)⟩,
   ⟨248, .base 0xffc714e3, .BTYPE (8168,r 28,r 14,.BNE), .BTYPE (8168,r 28,r 14,.BNE)⟩,
   ⟨252, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨256, .base 0x000e8813, .ITYPE (0,r 29,r 16,.ADDI), .ITYPE (0,r 29,r 16,.ADDI)⟩,
   ⟨260, .base 0x00787813, .ITYPE (7,r 16,r 16,.ANDI), .ITYPE (7,r 16,r 16,.ANDI)⟩,
   ⟨264, .base 0x00080c63, .BTYPE (24,r 0,r 16,.BEQ), .BTYPE (24,r 0,r 16,.BEQ)⟩,
   ⟨268, .base 0x40de0e33, .RTYPE (r 13,r 28,r 28,.SUB), .RTYPE (r 13,r 28,r 28,.SUB)⟩,
   ⟨272, .base 0x02fe6063, .BTYPE (32,r 15,r 28,.BLTU), .BTYPE (32,r 15,r 28,.BLTU)⟩,
   ⟨276, .base 0x00068713, .ITYPE (0,r 13,r 14,.ADDI), .ITYPE (0,r 13,r 14,.ADDI)⟩,
   ⟨280, .base 0x00f686b3, .RTYPE (r 15,r 13,r 13,.ADD), .RTYPE (r 15,r 13,r 13,.ADD)⟩,
   ⟨284, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨288, .base 0x00078713, .ITYPE (0,r 15,r 14,.ADDI), .ITYPE (0,r 15,r 14,.ADDI)⟩,
   ⟨292, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨296, .base 0x00100e13, .ITYPE (1,r 0,r 28,.ADDI), .ITYPE (1,r 0,r 28,.ADDI)⟩,
   ⟨300, .base 0x0200006f, .JAL (32,r 0), .JAL (32,r 0)⟩,
   ⟨304, .base 0xfff00e13, .ITYPE (4095,r 0,r 28,.ADDI), .ITYPE (4095,r 0,r 28,.ADDI)⟩,
   ⟨308, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨312, .base 0x00000e13, .ITYPE (0,r 0,r 28,.ADDI), .ITYPE (0,r 0,r 28,.ADDI)⟩,
   ⟨316, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨320, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨324, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨328, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨332, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨336, .base 0x085e1463, .BTYPE (136,r 5,r 28,.BNE), .BTYPE (136,r 5,r 28,.BNE)⟩,
   ⟨340, .base 0x00a00293, .ITYPE (10,r 0,r 5,.ADDI), .ITYPE (10,r 0,r 5,.ADDI)⟩,
   ⟨344, .base 0x065e9a63, .BTYPE (116,r 5,r 29,.BNE), .BTYPE (116,r 5,r 29,.BNE)⟩,
   ⟨348, .base 0x0205b803, .LOAD (32,r 11,r 16,false,8), .LOAD (32,r 11,r 16,false,8)⟩,
   ⟨352, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨356, .base 0x0305b023, .STORE (32,r 16,r 11,8), .STORE (32,r 16,r 11,8)⟩,
   ⟨360, .base 0xfff78813, .ITYPE (4095,r 15,r 16,.ADDI), .ITYPE (4095,r 15,r 16,.ADDI)⟩,
   ⟨364, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨368, .base 0x04587a63, .BTYPE (84,r 5,r 16,.BGEU), .BTYPE (84,r 5,r 16,.BGEU)⟩,
   ⟨372, .base 0x0305b803, .LOAD (48,r 11,r 16,false,8), .LOAD (48,r 11,r 16,false,8)⟩,
   ⟨376, .base 0x03000293, .ITYPE (48,r 0,r 5,.ADDI), .ITYPE (48,r 0,r 5,.ADDI)⟩,
   ⟨380, .base 0x02580e33, .MUL (r 5,r 16,r 28,⟨.Low,.Signed,.Signed⟩), .MUL (r 5,r 16,r 28,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨384, .base 0x00ce0e33, .RTYPE (r 12,r 28,r 28,.ADD), .RTYPE (r 12,r 28,r 28,.ADD)⟩,
   ⟨388, .base 0x00180813, .ITYPE (1,r 16,r 16,.ADDI), .ITYPE (1,r 16,r 16,.ADDI)⟩,
   ⟨392, .base 0x0105b283, .LOAD (16,r 11,r 5,false,8), .LOAD (16,r 11,r 5,false,8)⟩,
   ⟨396, .base 0x00581463, .BTYPE (8,r 5,r 16,.BNE), .BTYPE (8,r 5,r 16,.BNE)⟩,
   ⟨400, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨404, .base 0x0305b823, .STORE (48,r 16,r 11,8), .STORE (48,r 16,r 11,8)⟩,
   ⟨408, .base 0x0285b803, .LOAD (40,r 11,r 16,false,8), .LOAD (40,r 11,r 16,false,8)⟩,
   ⟨412, .base 0x010e3023, .STORE (0,r 16,r 28,8), .STORE (0,r 16,r 28,8)⟩,
   ⟨416, .base 0x00fe3423, .STORE (8,r 15,r 28,8), .STORE (8,r 15,r 28,8)⟩,
   ⟨420, .base 0x010e0e13, .ITYPE (16,r 28,r 28,.ADDI), .ITYPE (16,r 28,r 28,.ADDI)⟩,
   ⟨424, .base 0x00e502b3, .RTYPE (r 14,r 10,r 5,.ADD), .RTYPE (r 14,r 10,r 5,.ADD)⟩,
   ⟨428, .base 0x0002c803, .LOAD (0,r 5,r 16,true,1), .LOAD (0,r 5,r 16,true,1)⟩,
   ⟨432, .base 0x010e0023, .STORE (0,r 16,r 28,1), .STORE (0,r 16,r 28,1)⟩,
   ⟨436, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨440, .base 0x001e0e13, .ITYPE (1,r 28,r 28,.ADDI), .ITYPE (1,r 28,r 28,.ADDI)⟩,
   ⟨444, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨448, .base 0xfe0794e3, .BTYPE (8168,r 0,r 15,.BNE), .BTYPE (8168,r 0,r 15,.BNE)⟩,
   ⟨452, .base 0x0205b803, .LOAD (32,r 11,r 16,false,8), .LOAD (32,r 11,r 16,false,8)⟩,
   ⟨456, .base 0x00080863, .BTYPE (16,r 0,r 16,.BEQ), .BTYPE (16,r 0,r 16,.BEQ)⟩,
   ⟨460, .base 0x0085be03, .LOAD (8,r 11,r 28,false,8), .LOAD (8,r 11,r 28,false,8)⟩,
   ⟨464, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨468, .base 0xe69ff06f, .JAL (2096744,r 0), .JAL (2096744,r 0)⟩,
   ⟨472, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨476, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 480

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 14 => s.regs.get? .x14
  | .Regidx 15 => s.regs.get? .x15
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 17 => s.regs.get? .x17
  | .Regidx 28 => s.regs.get? .x28
  | .Regidx 29 => s.regs.get? .x29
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

def siteAt (index : Fin 120) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 120) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 120) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 120) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 120) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.CtlIdontwant.RISCV64
