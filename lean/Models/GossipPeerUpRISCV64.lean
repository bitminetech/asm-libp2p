import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GossipPeerUp

noncomputable section

namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf9010113, .ITYPE (3984,r 2,r 2,.ADDI), .ITYPE (3984,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨16, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨20, .base 0x0b800813, .ITYPE (184,r 0,r 16,.ADDI), .ITYPE (184,r 0,r 16,.ADDI)⟩,
   ⟨24, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨28, .base 0x53053703, .LOAD (1328,r 10,r 14,false,8), .LOAD (1328,r 10,r 14,false,8)⟩,
   ⟨32, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨36, .base 0x02e13023, .STORE (32,r 14,r 2,8), .STORE (32,r 14,r 2,8)⟩,
   ⟨40, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨44, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨48, .base 0x0ad73423, .STORE (168,r 13,r 14,8), .STORE (168,r 13,r 14,8)⟩,
   ⟨52, .base 0x0ad73823, .STORE (176,r 13,r 14,8), .STORE (176,r 13,r 14,8)⟩,
   ⟨56, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨60, .base 0xc84ff0ef, .JAL (2094212,r 1), .JAL (2094212,r 1)⟩,
   ⟨64, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨68, .base 0x4985b783, .LOAD (1176,r 11,r 15,false,8), .LOAD (1176,r 11,r 15,false,8)⟩,
   ⟨72, .base 0x03000813, .ITYPE (48,r 0,r 16,.ADDI), .ITYPE (48,r 0,r 16,.ADDI)⟩,
   ⟨76, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨80, .base 0x02f13c23, .STORE (56,r 15,r 2,8), .STORE (56,r 15,r 2,8)⟩,
   ⟨84, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨88, .base 0x04d13023, .STORE (64,r 13,r 2,8), .STORE (64,r 13,r 2,8)⟩,
   ⟨92, .base 0x04f13423, .STORE (72,r 15,r 2,8), .STORE (72,r 15,r 2,8)⟩,
   ⟨96, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨100, .base 0x00e585b3, .RTYPE (r 14,r 11,r 11,.ADD), .RTYPE (r 14,r 11,r 11,.ADD)⟩,
   ⟨104, .base 0x03810513, .ITYPE (56,r 2,r 10,.ADDI), .ITYPE (56,r 2,r 10,.ADDI)⟩,
   ⟨108, .base 0xb75f50ef, .JAL (2055028,r 1), .JAL (2055028,r 1)⟩,
   ⟨112, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨116, .base 0x02013703, .LOAD (32,r 2,r 14,false,8), .LOAD (32,r 2,r 14,false,8)⟩,
   ⟨120, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨124, .base 0x00873783, .LOAD (8,r 14,r 15,false,8), .LOAD (8,r 14,r 15,false,8)⟩,
   ⟨128, .base 0x69000813, .ITYPE (1680,r 0,r 16,.ADDI), .ITYPE (1680,r 0,r 16,.ADDI)⟩,
   ⟨132, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨136, .base 0x51053703, .LOAD (1296,r 10,r 14,false,8), .LOAD (1296,r 10,r 14,false,8)⟩,
   ⟨140, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨144, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨148, .base 0x00200693, .ITYPE (2,r 0,r 13,.ADDI), .ITYPE (2,r 0,r 13,.ADDI)⟩,
   ⟨152, .base 0x02d13c23, .STORE (56,r 13,r 2,8), .STORE (56,r 13,r 2,8)⟩,
   ⟨156, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨160, .base 0x04d13023, .STORE (64,r 13,r 2,8), .STORE (64,r 13,r 2,8)⟩,
   ⟨164, .base 0x04d13423, .STORE (72,r 13,r 2,8), .STORE (72,r 13,r 2,8)⟩,
   ⟨168, .base 0x48853703, .LOAD (1160,r 10,r 14,false,8), .LOAD (1160,r 10,r 14,false,8)⟩,
   ⟨172, .base 0x4b853783, .LOAD (1208,r 10,r 15,false,8), .LOAD (1208,r 10,r 15,false,8)⟩,
   ⟨176, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨180, .base 0x00100693, .ITYPE (1,r 0,r 13,.ADDI), .ITYPE (1,r 0,r 13,.ADDI)⟩,
   ⟨184, .base 0x00d70733, .RTYPE (r 13,r 14,r 14,.ADD), .RTYPE (r 13,r 14,r 14,.ADD)⟩,
   ⟨188, .base 0x04e13823, .STORE (80,r 14,r 2,8), .STORE (80,r 14,r 2,8)⟩,
   ⟨192, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨196, .base 0x05810613, .ITYPE (88,r 2,r 12,.ADDI), .ITYPE (88,r 2,r 12,.ADDI)⟩,
   ⟨200, .base 0x678090ef, .JAL (38520,r 1), .JAL (38520,r 1)⟩,
   ⟨204, .base 0x05813683, .LOAD (88,r 2,r 13,false,8), .LOAD (88,r 2,r 13,false,8)⟩,
   ⟨208, .base 0x02068463, .BTYPE (40,r 0,r 13,.BEQ), .BTYPE (40,r 0,r 13,.BEQ)⟩,
   ⟨212, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨216, .base 0x05810593, .ITYPE (88,r 2,r 11,.ADDI), .ITYPE (88,r 2,r 11,.ADDI)⟩,
   ⟨220, .base 0x06010613, .ITYPE (96,r 2,r 12,.ADDI), .ITYPE (96,r 2,r 12,.ADDI)⟩,
   ⟨224, .base 0xf70fb0ef, .JAL (2078576,r 1), .JAL (2078576,r 1)⟩,
   ⟨228, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨232, .base 0x02013703, .LOAD (32,r 2,r 14,false,8), .LOAD (32,r 2,r 14,false,8)⟩,
   ⟨236, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨240, .base 0x06013683, .LOAD (96,r 2,r 13,false,8), .LOAD (96,r 2,r 13,false,8)⟩,
   ⟨244, .base 0x04d73823, .STORE (80,r 13,r 14,8), .STORE (80,r 13,r 14,8)⟩,
   ⟨248, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨252, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨256, .base 0x07010113, .ITYPE (112,r 2,r 2,.ADDI), .ITYPE (112,r 2,r 2,.ADDI)⟩,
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

end Libp2p.GossipPeerUp.RISCV64
