import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.SeenAdd

noncomputable section

namespace Libp2p.SeenAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfd010113, .ITYPE (4048,r 2,r 2,.ADDI), .ITYPE (4048,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨16, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨20, .base 0x60053703, .LOAD (1536,r 10,r 14,false,8), .LOAD (1536,r 10,r 14,false,8)⟩,
   ⟨24, .base 0x56053783, .LOAD (1376,r 10,r 15,false,8), .LOAD (1376,r 10,r 15,false,8)⟩,
   ⟨28, .base 0x02f76063, .BTYPE (32,r 15,r 14,.BLTU), .BTYPE (32,r 15,r 14,.BLTU)⟩,
   ⟨32, .base 0x60050693, .ITYPE (1536,r 10,r 13,.ADDI), .ITYPE (1536,r 10,r 13,.ADDI)⟩,
   ⟨36, .base 0x55853603, .LOAD (1368,r 10,r 12,false,8), .LOAD (1368,r 10,r 12,false,8)⟩,
   ⟨40, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨44, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨48, .base 0x00e50533, .RTYPE (r 14,r 10,r 10,.ADD), .RTYPE (r 14,r 10,r 10,.ADD)⟩,
   ⟨52, .base 0x02058593, .ITYPE (32,r 11,r 11,.ADDI), .ITYPE (32,r 11,r 11,.ADDI)⟩,
   ⟨56, .base 0x499080ef, .JAL (35992,r 1), .JAL (35992,r 1)⟩,
   ⟨60, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨64, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨68, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨72, .base 0x00e50533, .RTYPE (r 14,r 10,r 10,.ADD), .RTYPE (r 14,r 10,r 10,.ADD)⟩,
   ⟨76, .base 0x00858593, .ITYPE (8,r 11,r 11,.ADDI), .ITYPE (8,r 11,r 11,.ADDI)⟩,
   ⟨80, .base 0xd51ff0ef, .JAL (2096464,r 1), .JAL (2096464,r 1)⟩,
   ⟨84, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨88, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨92, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨96, .base 0x0185b683, .LOAD (24,r 11,r 13,false,8), .LOAD (24,r 11,r 13,false,8)⟩,
   ⟨100, .base 0x00d63023, .STORE (0,r 13,r 12,8), .STORE (0,r 13,r 12,8)⟩,
   ⟨104, .base 0x55853703, .LOAD (1368,r 10,r 14,false,8), .LOAD (1368,r 10,r 14,false,8)⟩,
   ⟨108, .base 0x06000793, .ITYPE (96,r 0,r 15,.ADDI), .ITYPE (96,r 0,r 15,.ADDI)⟩,
   ⟨112, .base 0x02f687b3, .MUL (r 15,r 13,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 13,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨116, .base 0x00e78733, .RTYPE (r 14,r 15,r 14,.ADD), .RTYPE (r 14,r 15,r 14,.ADD)⟩,
   ⟨120, .base 0x00e50733, .RTYPE (r 14,r 10,r 14,.ADD), .RTYPE (r 14,r 10,r 14,.ADD)⟩,
   ⟨124, .base 0x0385b783, .LOAD (56,r 11,r 15,false,8), .LOAD (56,r 11,r 15,false,8)⟩,
   ⟨128, .base 0x00f73023, .STORE (0,r 15,r 14,8), .STORE (0,r 15,r 14,8)⟩,
   ⟨132, .base 0x0405b783, .LOAD (64,r 11,r 15,false,8), .LOAD (64,r 11,r 15,false,8)⟩,
   ⟨136, .base 0x00f73423, .STORE (8,r 15,r 14,8), .STORE (8,r 15,r 14,8)⟩,
   ⟨140, .base 0x0485b783, .LOAD (72,r 11,r 15,false,8), .LOAD (72,r 11,r 15,false,8)⟩,
   ⟨144, .base 0x00f73823, .STORE (16,r 15,r 14,8), .STORE (16,r 15,r 14,8)⟩,
   ⟨148, .base 0x0505b783, .LOAD (80,r 11,r 15,false,8), .LOAD (80,r 11,r 15,false,8)⟩,
   ⟨152, .base 0x00f73c23, .STORE (24,r 15,r 14,8), .STORE (24,r 15,r 14,8)⟩,
   ⟨156, .base 0x0585b783, .LOAD (88,r 11,r 15,false,8), .LOAD (88,r 11,r 15,false,8)⟩,
   ⟨160, .base 0x02f73023, .STORE (32,r 15,r 14,8), .STORE (32,r 15,r 14,8)⟩,
   ⟨164, .base 0x0605b783, .LOAD (96,r 11,r 15,false,8), .LOAD (96,r 11,r 15,false,8)⟩,
   ⟨168, .base 0x02f73423, .STORE (40,r 15,r 14,8), .STORE (40,r 15,r 14,8)⟩,
   ⟨172, .base 0x0685b783, .LOAD (104,r 11,r 15,false,8), .LOAD (104,r 11,r 15,false,8)⟩,
   ⟨176, .base 0x02f73823, .STORE (48,r 15,r 14,8), .STORE (48,r 15,r 14,8)⟩,
   ⟨180, .base 0x0705b783, .LOAD (112,r 11,r 15,false,8), .LOAD (112,r 11,r 15,false,8)⟩,
   ⟨184, .base 0x04f73023, .STORE (64,r 15,r 14,8), .STORE (64,r 15,r 14,8)⟩,
   ⟨188, .base 0x02073c23, .STORE (56,r 0,r 14,8), .STORE (56,r 0,r 14,8)⟩,
   ⟨192, .base 0x04073423, .STORE (72,r 0,r 14,8), .STORE (72,r 0,r 14,8)⟩,
   ⟨196, .base 0x04073823, .STORE (80,r 0,r 14,8), .STORE (80,r 0,r 14,8)⟩,
   ⟨200, .base 0x04073c23, .STORE (88,r 0,r 14,8), .STORE (88,r 0,r 14,8)⟩,
   ⟨204, .base 0x56053703, .LOAD (1376,r 10,r 14,false,8), .LOAD (1376,r 10,r 14,false,8)⟩,
   ⟨208, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨212, .base 0x00e6e463, .BTYPE (8,r 14,r 13,.BLTU), .BTYPE (8,r 14,r 13,.BLTU)⟩,
   ⟨216, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨220, .base 0x5ed53c23, .STORE (1528,r 13,r 10,8), .STORE (1528,r 13,r 10,8)⟩,
   ⟨224, .base 0x60053703, .LOAD (1536,r 10,r 14,false,8), .LOAD (1536,r 10,r 14,false,8)⟩,
   ⟨228, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨232, .base 0x60e53023, .STORE (1536,r 14,r 10,8), .STORE (1536,r 14,r 10,8)⟩,
   ⟨236, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨240, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨244, .base 0x03010113, .ITYPE (48,r 2,r 2,.ADDI), .ITYPE (48,r 2,r 2,.ADDI)⟩,
   ⟨248, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 252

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

def siteAt (index : Fin 63) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 63) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 63) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 63) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 63) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.SeenAdd.RISCV64
