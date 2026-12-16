import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GSSendSub

noncomputable section

namespace Libp2p.GSSendSub.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfe010113, .ITYPE (-32,r 2,r 2,.ADDI), .ITYPE (-32,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨16, .base 0x0305b603, .LOAD (48,r 11,r 12,false,8), .LOAD (48,r 11,r 12,false,8)⟩,
   ⟨20, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨24, .base 0x01063603, .LOAD (16,r 12,r 12,false,8), .LOAD (16,r 12,r 12,false,8)⟩,
   ⟨28, .base 0x00160693, .ITYPE (1,r 12,r 13,.ADDI), .ITYPE (1,r 12,r 13,.ADDI)⟩,
   ⟨32, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨36, .base 0x00765613, .SHIFTIOP (7,r 12,r 12,.SRLI), .SHIFTIOP (7,r 12,r 12,.SRLI)⟩,
   ⟨40, .base 0xfe061ce3, .BTYPE (-8,r 0,r 12,.BNE), .BTYPE (-8,r 0,r 12,.BNE)⟩,
   ⟨44, .base 0x0405b603, .LOAD (64,r 11,r 12,false,8), .LOAD (64,r 11,r 12,false,8)⟩,
   ⟨48, .base 0x00c686b3, .RTYPE (r 12,r 13,r 13,.ADD), .RTYPE (r 12,r 13,r 13,.ADD)⟩,
   ⟨52, .base 0x00c686b3, .RTYPE (r 12,r 13,r 13,.ADD), .RTYPE (r 12,r 13,r 13,.ADD)⟩,
   ⟨56, .base 0x0485b603, .LOAD (72,r 11,r 12,false,8), .LOAD (72,r 11,r 12,false,8)⟩,
   ⟨60, .base 0x00c686b3, .RTYPE (r 12,r 13,r 13,.ADD), .RTYPE (r 12,r 13,r 13,.ADD)⟩,
   ⟨64, .base 0x00c686b3, .RTYPE (r 12,r 13,r 13,.ADD), .RTYPE (r 12,r 13,r 13,.ADD)⟩,
   ⟨68, .base 0x0385b603, .LOAD (56,r 11,r 12,false,8), .LOAD (56,r 11,r 12,false,8)⟩,
   ⟨72, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨76, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨80, .base 0x00765613, .SHIFTIOP (7,r 12,r 12,.SRLI), .SHIFTIOP (7,r 12,r 12,.SRLI)⟩,
   ⟨84, .base 0xfe061ce3, .BTYPE (-8,r 0,r 12,.BNE), .BTYPE (-8,r 0,r 12,.BNE)⟩,
   ⟨88, .base 0x00d5b823, .STORE (16,r 13,r 11,8), .STORE (16,r 13,r 11,8)⟩,
   ⟨92, .base 0x00100613, .ITYPE (1,r 0,r 12,.ADDI), .ITYPE (1,r 0,r 12,.ADDI)⟩,
   ⟨96, .base 0x00c5bc23, .STORE (24,r 12,r 11,8), .STORE (24,r 12,r 11,8)⟩,
   ⟨100, .base 0x35d090ef, .JAL (39772,r 1), .JAL (39772,r 1)⟩,
   ⟨104, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨108, .base 0x0085b603, .LOAD (8,r 11,r 12,false,8), .LOAD (8,r 11,r 12,false,8)⟩,
   ⟨112, .base 0x0e060663, .BTYPE (236,r 0,r 12,.BEQ), .BTYPE (236,r 0,r 12,.BEQ)⟩,
   ⟨116, .base 0x00813683, .LOAD (8,r 2,r 13,false,8), .LOAD (8,r 2,r 13,false,8)⟩,
   ⟨120, .base 0x00c68633, .RTYPE (r 12,r 13,r 12,.ADD), .RTYPE (r 12,r 13,r 12,.ADD)⟩,
   ⟨124, .base 0x00800713, .ITYPE (8,r 0,r 14,.ADDI), .ITYPE (8,r 0,r 14,.ADDI)⟩,
   ⟨128, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨132, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨136, .base 0x0385b703, .LOAD (56,r 11,r 14,false,8), .LOAD (56,r 11,r 14,false,8)⟩,
   ⟨140, .base 0x08000813, .ITYPE (128,r 0,r 16,.ADDI), .ITYPE (128,r 0,r 16,.ADDI)⟩,
   ⟨144, .base 0x01076c63, .BTYPE (24,r 16,r 14,.BLTU), .BTYPE (24,r 16,r 14,.BLTU)⟩,
   ⟨148, .base 0x08076793, .ITYPE (128,r 14,r 15,.ORI), .ITYPE (128,r 14,r 15,.ORI)⟩,
   ⟨152, .base 0x00f60023, .STORE (0,r 15,r 12,1), .STORE (0,r 15,r 12,1)⟩,
   ⟨156, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨160, .base 0x00775713, .SHIFTIOP (7,r 14,r 14,.SRLI), .SHIFTIOP (7,r 14,r 14,.SRLI)⟩,
   ⟨164, .base 0xfedff06f, .JAL (-20,r 0), .JAL (-20,r 0)⟩,
   ⟨168, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨172, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨176, .base 0x01200713, .ITYPE (18,r 0,r 14,.ADDI), .ITYPE (18,r 0,r 14,.ADDI)⟩,
   ⟨180, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨184, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨188, .base 0x0305b703, .LOAD (48,r 11,r 14,false,8), .LOAD (48,r 11,r 14,false,8)⟩,
   ⟨192, .base 0x00e68733, .RTYPE (r 14,r 13,r 14,.ADD), .RTYPE (r 14,r 13,r 14,.ADD)⟩,
   ⟨196, .base 0x01073703, .LOAD (16,r 14,r 14,false,8), .LOAD (16,r 14,r 14,false,8)⟩,
   ⟨200, .base 0x01076c63, .BTYPE (24,r 16,r 14,.BLTU), .BTYPE (24,r 16,r 14,.BLTU)⟩,
   ⟨204, .base 0x08076793, .ITYPE (128,r 14,r 15,.ORI), .ITYPE (128,r 14,r 15,.ORI)⟩,
   ⟨208, .base 0x00f60023, .STORE (0,r 15,r 12,1), .STORE (0,r 15,r 12,1)⟩,
   ⟨212, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨216, .base 0x00775713, .SHIFTIOP (7,r 14,r 14,.SRLI), .SHIFTIOP (7,r 14,r 14,.SRLI)⟩,
   ⟨220, .base 0xfedff06f, .JAL (-20,r 0), .JAL (-20,r 0)⟩,
   ⟨224, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨228, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨232, .base 0x0305b703, .LOAD (48,r 11,r 14,false,8), .LOAD (48,r 11,r 14,false,8)⟩,
   ⟨236, .base 0x00e68733, .RTYPE (r 14,r 13,r 14,.ADD), .RTYPE (r 14,r 13,r 14,.ADD)⟩,
   ⟨240, .base 0x01073783, .LOAD (16,r 14,r 15,false,8), .LOAD (16,r 14,r 15,false,8)⟩,
   ⟨244, .base 0x02070713, .ITYPE (32,r 14,r 14,.ADDI), .ITYPE (32,r 14,r 14,.ADDI)⟩,
   ⟨248, .base 0x00078e63, .BTYPE (28,r 0,r 15,.BEQ), .BTYPE (28,r 0,r 15,.BEQ)⟩,
   ⟨252, .base 0x00074803, .LOAD (0,r 14,r 16,true,1), .LOAD (0,r 14,r 16,true,1)⟩,
   ⟨256, .base 0x01060023, .STORE (0,r 16,r 12,1), .STORE (0,r 16,r 12,1)⟩,
   ⟨260, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨264, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨268, .base 0xfff78793, .ITYPE (-1,r 15,r 15,.ADDI), .ITYPE (-1,r 15,r 15,.ADDI)⟩,
   ⟨272, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨276, .base 0x0405b703, .LOAD (64,r 11,r 14,false,8), .LOAD (64,r 11,r 14,false,8)⟩,
   ⟨280, .base 0x00070c63, .BTYPE (24,r 0,r 14,.BEQ), .BTYPE (24,r 0,r 14,.BEQ)⟩,
   ⟨284, .base 0x01800793, .ITYPE (24,r 0,r 15,.ADDI), .ITYPE (24,r 0,r 15,.ADDI)⟩,
   ⟨288, .base 0x00f60023, .STORE (0,r 15,r 12,1), .STORE (0,r 15,r 12,1)⟩,
   ⟨292, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨296, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨300, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨304, .base 0x0485b703, .LOAD (72,r 11,r 14,false,8), .LOAD (72,r 11,r 14,false,8)⟩,
   ⟨308, .base 0x00070c63, .BTYPE (24,r 0,r 14,.BEQ), .BTYPE (24,r 0,r 14,.BEQ)⟩,
   ⟨312, .base 0x02000793, .ITYPE (32,r 0,r 15,.ADDI), .ITYPE (32,r 0,r 15,.ADDI)⟩,
   ⟨316, .base 0x00f60023, .STORE (0,r 15,r 12,1), .STORE (0,r 15,r 12,1)⟩,
   ⟨320, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨324, .base 0x00e60023, .STORE (0,r 14,r 12,1), .STORE (0,r 14,r 12,1)⟩,
   ⟨328, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨332, .base 0x00068513, .ITYPE (0,r 13,r 10,.ADDI), .ITYPE (0,r 13,r 10,.ADDI)⟩,
   ⟨336, .base 0x0285b683, .LOAD (40,r 11,r 13,false,8), .LOAD (40,r 11,r 13,false,8)⟩,
   ⟨340, .base 0x00d5b423, .STORE (8,r 13,r 11,8), .STORE (8,r 13,r 11,8)⟩,
   ⟨344, .base 0xd49ff0ef, .JAL (-696,r 1), .JAL (-696,r 1)⟩,
   ⟨348, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨352, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨356, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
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

end Libp2p.GSSendSub.RISCV64
