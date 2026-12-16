import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamNew

noncomputable section

namespace Libp2p.StreamNew.RISCV64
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
   ⟨20, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨24, .base 0x00f507b3, .RTYPE (r 15,r 10,r 15,.ADD), .RTYPE (r 15,r 10,r 15,.ADD)⟩,
   ⟨28, .base 0x5f87b783, .LOAD (1528,r 15,r 15,false,8), .LOAD (1528,r 15,r 15,false,8)⟩,
   ⟨32, .base 0x0087d793, .SHIFTIOP (8,r 15,r 15,.SRLI), .SHIFTIOP (8,r 15,r 15,.SRLI)⟩,
   ⟨36, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨40, .base 0x00050593, .ITYPE (0,r 10,r 11,.ADDI), .ITYPE (0,r 10,r 11,.ADDI)⟩,
   ⟨44, .base 0x5205b683, .LOAD (1312,r 11,r 13,false,8), .LOAD (1312,r 11,r 13,false,8)⟩,
   ⟨48, .base 0x02d13423, .STORE (40,r 13,r 2,8), .STORE (40,r 13,r 2,8)⟩,
   ⟨52, .base 0x5285b683, .LOAD (1320,r 11,r 13,false,8), .LOAD (1320,r 11,r 13,false,8)⟩,
   ⟨56, .base 0x00f6f6b3, .RTYPE (r 15,r 13,r 13,.AND), .RTYPE (r 15,r 13,r 13,.AND)⟩,
   ⟨60, .base 0x02d13823, .STORE (48,r 13,r 2,8), .STORE (48,r 13,r 2,8)⟩,
   ⟨64, .base 0x17000693, .ITYPE (368,r 0,r 13,.ADDI), .ITYPE (368,r 0,r 13,.ADDI)⟩,
   ⟨68, .base 0x02d13c23, .STORE (56,r 13,r 2,8), .STORE (56,r 13,r 2,8)⟩,
   ⟨72, .base 0x02810513, .ITYPE (40,r 2,r 10,.ADDI), .ITYPE (40,r 2,r 10,.ADDI)⟩,
   ⟨76, .base 0xfd4f90ef, .JAL (2070484,r 1), .JAL (2070484,r 1)⟩,
   ⟨80, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨84, .base 0x00063683, .LOAD (0,r 12,r 13,false,8), .LOAD (0,r 12,r 13,false,8)⟩,
   ⟨88, .base 0x0c068663, .BTYPE (204,r 0,r 13,.BEQ), .BTYPE (204,r 0,r 13,.BEQ)⟩,
   ⟨92, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨96, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨100, .base 0x00d50833, .RTYPE (r 13,r 10,r 16,.ADD), .RTYPE (r 13,r 10,r 16,.ADD)⟩,
   ⟨104, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨108, .base 0x00e508b3, .RTYPE (r 14,r 10,r 17,.ADD), .RTYPE (r 14,r 10,r 17,.ADD)⟩,
   ⟨112, .base 0x51053783, .LOAD (1296,r 10,r 15,false,8), .LOAD (1296,r 10,r 15,false,8)⟩,
   ⟨116, .base 0x40f70733, .RTYPE (r 15,r 14,r 14,.SUB), .RTYPE (r 15,r 14,r 14,.SUB)⟩,
   ⟨120, .base 0x000d97b7, .UTYPE (217,r 15,.LUI), .UTYPE (217,r 15,.LUI)⟩,
   ⟨124, .base 0xfd978793, .ITYPE (4057,r 15,r 15,.ADDI), .ITYPE (4057,r 15,r 15,.ADDI)⟩,
   ⟨128, .base 0x00d79793, .SHIFTIOP (13,r 15,r 15,.SLLI), .SHIFTIOP (13,r 15,r 15,.SLLI)⟩,
   ⟨132, .base 0xfb278793, .ITYPE (4018,r 15,r 15,.ADDI), .ITYPE (4018,r 15,r 15,.ADDI)⟩,
   ⟨136, .base 0x02f70733, .MUL (r 15,r 14,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 14,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨140, .base 0x01b71713, .SHIFTIOP (27,r 14,r 14,.SLLI), .SHIFTIOP (27,r 14,r 14,.SLLI)⟩,
   ⟨144, .base 0x02075713, .SHIFTIOP (32,r 14,r 14,.SRLI), .SHIFTIOP (32,r 14,r 14,.SRLI)⟩,
   ⟨148, .base 0x00e83423, .STORE (8,r 14,r 16,8), .STORE (8,r 14,r 16,8)⟩,
   ⟨152, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨156, .base 0x00e83823, .STORE (16,r 14,r 16,8), .STORE (16,r 14,r 16,8)⟩,
   ⟨160, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨164, .base 0x00e83c23, .STORE (24,r 14,r 16,8), .STORE (24,r 14,r 16,8)⟩,
   ⟨168, .base 0x0108b703, .LOAD (16,r 17,r 14,false,8), .LOAD (16,r 17,r 14,false,8)⟩,
   ⟨172, .base 0x02e83c23, .STORE (56,r 14,r 16,8), .STORE (56,r 14,r 16,8)⟩,
   ⟨176, .base 0x00040737, .UTYPE (64,r 14,.LUI), .UTYPE (64,r 14,.LUI)⟩,
   ⟨180, .base 0x04e83023, .STORE (64,r 14,r 16,8), .STORE (64,r 14,r 16,8)⟩,
   ⟨184, .base 0x04e83423, .STORE (72,r 14,r 16,8), .STORE (72,r 14,r 16,8)⟩,
   ⟨188, .base 0xfff00713, .ITYPE (4095,r 0,r 14,.ADDI), .ITYPE (4095,r 0,r 14,.ADDI)⟩,
   ⟨192, .base 0x04e83c23, .STORE (88,r 14,r 16,8), .STORE (88,r 14,r 16,8)⟩,
   ⟨196, .base 0x06e83023, .STORE (96,r 14,r 16,8), .STORE (96,r 14,r 16,8)⟩,
   ⟨200, .base 0x06e83c23, .STORE (120,r 14,r 16,8), .STORE (120,r 14,r 16,8)⟩,
   ⟨204, .base 0x5f08b703, .LOAD (1520,r 17,r 14,false,8), .LOAD (1520,r 17,r 14,false,8)⟩,
   ⟨208, .base 0x06e83823, .STORE (112,r 14,r 16,8), .STORE (112,r 14,r 16,8)⟩,
   ⟨212, .base 0x02813783, .LOAD (40,r 2,r 15,false,8), .LOAD (40,r 2,r 15,false,8)⟩,
   ⟨216, .base 0x40f686b3, .RTYPE (r 15,r 13,r 13,.SUB), .RTYPE (r 15,r 13,r 13,.SUB)⟩,
   ⟨220, .base 0x001d3837, .UTYPE (467,r 16,.LUI), .UTYPE (467,r 16,.LUI)⟩,
   ⟨224, .base 0x7a780813, .ITYPE (1959,r 16,r 16,.ADDI), .ITYPE (1959,r 16,r 16,.ADDI)⟩,
   ⟨228, .base 0x00c81813, .SHIFTIOP (12,r 16,r 16,.SLLI), .SHIFTIOP (12,r 16,r 16,.SLLI)⟩,
   ⟨232, .base 0xf4e80813, .ITYPE (3918,r 16,r 16,.ADDI), .ITYPE (3918,r 16,r 16,.ADDI)⟩,
   ⟨236, .base 0x030686b3, .MUL (r 16,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨240, .base 0x01b69693, .SHIFTIOP (27,r 13,r 13,.SLLI), .SHIFTIOP (27,r 13,r 13,.SLLI)⟩,
   ⟨244, .base 0x0206d693, .SHIFTIOP (32,r 13,r 13,.SRLI), .SHIFTIOP (32,r 13,r 13,.SRLI)⟩,
   ⟨248, .base 0x5ed8b823, .STORE (1520,r 13,r 17,8), .STORE (1520,r 13,r 17,8)⟩,
   ⟨252, .base 0x5f88b803, .LOAD (1528,r 17,r 16,false,8), .LOAD (1528,r 17,r 16,false,8)⟩,
   ⟨256, .base 0x00180813, .ITYPE (1,r 16,r 16,.ADDI), .ITYPE (1,r 16,r 16,.ADDI)⟩,
   ⟨260, .base 0x5f08bc23, .STORE (1528,r 16,r 17,8), .STORE (1528,r 16,r 17,8)⟩,
   ⟨264, .base 0x00170813, .ITYPE (1,r 14,r 16,.ADDI), .ITYPE (1,r 14,r 16,.ADDI)⟩,
   ⟨268, .base 0x00080c63, .BTYPE (24,r 0,r 16,.BEQ), .BTYPE (24,r 0,r 16,.BEQ)⟩,
   ⟨272, .base 0x17000813, .ITYPE (368,r 0,r 16,.ADDI), .ITYPE (368,r 0,r 16,.ADDI)⟩,
   ⟨276, .base 0x03070733, .MUL (r 16,r 14,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 14,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨280, .base 0x00e78733, .RTYPE (r 14,r 15,r 14,.ADD), .RTYPE (r 14,r 15,r 14,.ADD)⟩,
   ⟨284, .base 0x00e50733, .RTYPE (r 14,r 10,r 14,.ADD), .RTYPE (r 14,r 10,r 14,.ADD)⟩,
   ⟨288, .base 0x06d73c23, .STORE (120,r 13,r 14,8), .STORE (120,r 13,r 14,8)⟩,
   ⟨292, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨296, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨300, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨304, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 308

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

def siteAt (index : Fin 77) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 77) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 77) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 77) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 77) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamNew.RISCV64
