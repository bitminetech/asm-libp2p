import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.CtlExtensions

noncomputable section

namespace Libp2p.CtlExtensions.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0105b603, .LOAD (16,r 11,r 12,false,8), .LOAD (16,r 11,r 12,false,8)⟩,
   ⟨4, .base 0x03067613, .ITYPE (48,r 12,r 12,.ANDI), .ITYPE (48,r 12,r 12,.ANDI)⟩,
   ⟨8, .base 0x16061663, .BTYPE (364,r 0,r 12,.BNE), .BTYPE (364,r 0,r 12,.BNE)⟩,
   ⟨12, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨16, .base 0x0005b803, .LOAD (0,r 11,r 16,false,8), .LOAD (0,r 11,r 16,false,8)⟩,
   ⟨20, .base 0x01050533, .RTYPE (r 16,r 10,r 10,.ADD), .RTYPE (r 16,r 10,r 10,.ADD)⟩,
   ⟨24, .base 0x0085be03, .LOAD (8,r 11,r 28,false,8), .LOAD (8,r 11,r 28,false,8)⟩,
   ⟨28, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨32, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨36, .base 0x100e0063, .BTYPE (256,r 0,r 28,.BEQ), .BTYPE (256,r 0,r 28,.BEQ)⟩,
   ⟨40, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨44, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨48, .base 0x0fc6f663, .BTYPE (236,r 28,r 13,.BGEU), .BTYPE (236,r 28,r 13,.BGEU)⟩,
   ⟨52, .base 0x00d502b3, .RTYPE (r 13,r 10,r 5,.ADD), .RTYPE (r 13,r 10,r 5,.ADD)⟩,
   ⟨56, .base 0x0002c803, .LOAD (0,r 5,r 16,true,1), .LOAD (0,r 5,r 16,true,1)⟩,
   ⟨60, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨64, .base 0x03f00293, .ITYPE (63,r 0,r 5,.ADDI), .ITYPE (63,r 0,r 5,.ADDI)⟩,
   ⟨68, .base 0x02570263, .BTYPE (36,r 5,r 14,.BEQ), .BTYPE (36,r 5,r 14,.BEQ)⟩,
   ⟨72, .base 0x00080893, .ITYPE (0,r 16,r 17,.ADDI), .ITYPE (0,r 16,r 17,.ADDI)⟩,
   ⟨76, .base 0x07f8f893, .ITYPE (127,r 17,r 17,.ANDI), .ITYPE (127,r 17,r 17,.ANDI)⟩,
   ⟨80, .base 0x00e898b3, .RTYPE (r 14,r 17,r 17,.SLL), .RTYPE (r 14,r 17,r 17,.SLL)⟩,
   ⟨84, .base 0x011787b3, .RTYPE (r 17,r 15,r 15,.ADD), .RTYPE (r 17,r 15,r 15,.ADD)⟩,
   ⟨88, .base 0x08000293, .ITYPE (128,r 0,r 5,.ADDI), .ITYPE (128,r 0,r 5,.ADDI)⟩,
   ⟨92, .base 0x00586863, .BTYPE (16,r 5,r 16,.BLTU), .BTYPE (16,r 5,r 16,.BLTU)⟩,
   ⟨96, .base 0x00770713, .ITYPE (7,r 14,r 14,.ADDI), .ITYPE (7,r 14,r 14,.ADDI)⟩,
   ⟨100, .base 0xfcdff06f, .JAL (2097100,r 0), .JAL (2097100,r 0)⟩,
   ⟨104, .base 0x0a081a63, .BTYPE (180,r 0,r 16,.BNE), .BTYPE (180,r 0,r 16,.BNE)⟩,
   ⟨108, .base 0x080e9063, .BTYPE (128,r 0,r 29,.BNE), .BTYPE (128,r 0,r 29,.BNE)⟩,
   ⟨112, .base 0x00800293, .ITYPE (8,r 0,r 5,.ADDI), .ITYPE (8,r 0,r 5,.ADDI)⟩,
   ⟨116, .base 0x0a57e463, .BTYPE (168,r 5,r 15,.BLTU), .BTYPE (168,r 5,r 15,.BLTU)⟩,
   ⟨120, .base 0x00078e93, .ITYPE (0,r 15,r 29,.ADDI), .ITYPE (0,r 15,r 29,.ADDI)⟩,
   ⟨124, .base 0x00078813, .ITYPE (0,r 15,r 16,.ADDI), .ITYPE (0,r 15,r 16,.ADDI)⟩,
   ⟨128, .base 0x00787813, .ITYPE (7,r 16,r 16,.ANDI), .ITYPE (7,r 16,r 16,.ANDI)⟩,
   ⟨132, .base 0xfa0802e3, .BTYPE (8100,r 0,r 16,.BEQ), .BTYPE (8100,r 0,r 16,.BEQ)⟩,
   ⟨136, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨140, .base 0xf8580ee3, .BTYPE (8092,r 5,r 16,.BEQ), .BTYPE (8092,r 5,r 16,.BEQ)⟩,
   ⟨144, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨148, .base 0x02580063, .BTYPE (32,r 5,r 16,.BEQ), .BTYPE (32,r 5,r 16,.BEQ)⟩,
   ⟨152, .base 0x00500293, .ITYPE (5,r 0,r 5,.ADDI), .ITYPE (5,r 0,r 5,.ADDI)⟩,
   ⟨156, .base 0x08581063, .BTYPE (128,r 5,r 16,.BNE), .BTYPE (128,r 5,r 16,.BNE)⟩,
   ⟨160, .base 0x40de0e33, .RTYPE (r 13,r 28,r 28,.SUB), .RTYPE (r 13,r 28,r 28,.SUB)⟩,
   ⟨164, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨168, .base 0x065e6a63, .BTYPE (116,r 5,r 28,.BLTU), .BTYPE (116,r 5,r 28,.BLTU)⟩,
   ⟨172, .base 0x02000e13, .ITYPE (32,r 0,r 28,.ADDI), .ITYPE (32,r 0,r 28,.ADDI)⟩,
   ⟨176, .base 0x0140006f, .JAL (20,r 0), .JAL (20,r 0)⟩,
   ⟨180, .base 0x40de0e33, .RTYPE (r 13,r 28,r 28,.SUB), .RTYPE (r 13,r 28,r 28,.SUB)⟩,
   ⟨184, .base 0x00800293, .ITYPE (8,r 0,r 5,.ADDI), .ITYPE (8,r 0,r 5,.ADDI)⟩,
   ⟨188, .base 0x065e6063, .BTYPE (96,r 5,r 28,.BLTU), .BTYPE (96,r 5,r 28,.BLTU)⟩,
   ⟨192, .base 0x04000e13, .ITYPE (64,r 0,r 28,.ADDI), .ITYPE (64,r 0,r 28,.ADDI)⟩,
   ⟨196, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨200, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨204, .base 0x00d502b3, .RTYPE (r 13,r 10,r 5,.ADD), .RTYPE (r 13,r 10,r 5,.ADD)⟩,
   ⟨208, .base 0x0002c803, .LOAD (0,r 5,r 16,true,1), .LOAD (0,r 5,r 16,true,1)⟩,
   ⟨212, .base 0x00e81833, .RTYPE (r 14,r 16,r 16,.SLL), .RTYPE (r 14,r 16,r 16,.SLL)⟩,
   ⟨216, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨220, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨224, .base 0x00870713, .ITYPE (8,r 14,r 14,.ADDI), .ITYPE (8,r 14,r 14,.ADDI)⟩,
   ⟨228, .base 0xffc714e3, .BTYPE (8168,r 28,r 14,.BNE), .BTYPE (8168,r 28,r 14,.BNE)⟩,
   ⟨232, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨236, .base 0x000e8813, .ITYPE (0,r 29,r 16,.ADDI), .ITYPE (0,r 29,r 16,.ADDI)⟩,
   ⟨240, .base 0x00787813, .ITYPE (7,r 16,r 16,.ANDI), .ITYPE (7,r 16,r 16,.ANDI)⟩,
   ⟨244, .base 0x00080c63, .BTYPE (24,r 0,r 16,.BEQ), .BTYPE (24,r 0,r 16,.BEQ)⟩,
   ⟨248, .base 0x40de0e33, .RTYPE (r 13,r 28,r 28,.SUB), .RTYPE (r 13,r 28,r 28,.SUB)⟩,
   ⟨252, .base 0x02fe6063, .BTYPE (32,r 15,r 28,.BLTU), .BTYPE (32,r 15,r 28,.BLTU)⟩,
   ⟨256, .base 0x00068713, .ITYPE (0,r 13,r 14,.ADDI), .ITYPE (0,r 13,r 14,.ADDI)⟩,
   ⟨260, .base 0x00f686b3, .RTYPE (r 15,r 13,r 13,.ADD), .RTYPE (r 15,r 13,r 13,.ADD)⟩,
   ⟨264, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨268, .base 0x00078713, .ITYPE (0,r 15,r 14,.ADDI), .ITYPE (0,r 15,r 14,.ADDI)⟩,
   ⟨272, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨276, .base 0x00100e13, .ITYPE (1,r 0,r 28,.ADDI), .ITYPE (1,r 0,r 28,.ADDI)⟩,
   ⟨280, .base 0x0200006f, .JAL (32,r 0), .JAL (32,r 0)⟩,
   ⟨284, .base 0xfff00e13, .ITYPE (4095,r 0,r 28,.ADDI), .ITYPE (4095,r 0,r 28,.ADDI)⟩,
   ⟨288, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨292, .base 0x00000e13, .ITYPE (0,r 0,r 28,.ADDI), .ITYPE (0,r 0,r 28,.ADDI)⟩,
   ⟨296, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨300, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨304, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨308, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨312, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨316, .base 0x005e1e63, .BTYPE (28,r 5,r 28,.BNE), .BTYPE (28,r 5,r 28,.BNE)⟩,
   ⟨320, .base 0x05000293, .ITYPE (80,r 0,r 5,.ADDI), .ITYPE (80,r 0,r 5,.ADDI)⟩,
   ⟨324, .base 0x005e9463, .BTYPE (8,r 5,r 29,.BNE), .BTYPE (8,r 5,r 29,.BNE)⟩,
   ⟨328, .base 0x00070613, .ITYPE (0,r 14,r 12,.ADDI), .ITYPE (0,r 14,r 12,.ADDI)⟩,
   ⟨332, .base 0x0085be03, .LOAD (8,r 11,r 28,false,8), .LOAD (8,r 11,r 28,false,8)⟩,
   ⟨336, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨340, .base 0xed5ff06f, .JAL (2096852,r 0), .JAL (2096852,r 0)⟩,
   ⟨344, .base 0x0105b803, .LOAD (16,r 11,r 16,false,8), .LOAD (16,r 11,r 16,false,8)⟩,
   ⟨348, .base 0x00060463, .BTYPE (8,r 0,r 12,.BEQ), .BTYPE (8,r 0,r 12,.BEQ)⟩,
   ⟨352, .base 0x04086813, .ITYPE (64,r 16,r 16,.ORI), .ITYPE (64,r 16,r 16,.ORI)⟩,
   ⟨356, .base 0x02086813, .ITYPE (32,r 16,r 16,.ORI), .ITYPE (32,r 16,r 16,.ORI)⟩,
   ⟨360, .base 0x0105b823, .STORE (16,r 16,r 11,8), .STORE (16,r 16,r 11,8)⟩,
   ⟨364, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨368, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨372, .base 0x02058513, .ITYPE (32,r 11,r 10,.ADDI), .ITYPE (32,r 11,r 10,.ADDI)⟩,
   ⟨376, .base 0x01858593, .ITYPE (24,r 11,r 11,.ADDI), .ITYPE (24,r 11,r 11,.ADDI)⟩]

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

def executableExtent : Nat := 380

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

def siteAt (index : Fin 95) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 95) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 95) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 95) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 95) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.CtlExtensions.RISCV64
