import Requirements.DecayRISCV64Equal
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ScoreDecay

noncomputable section

namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfc010113, .ITYPE (4032,r 2,r 2,.ADDI), .ITYPE (4032,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00913423, .STORE (8,r 9,r 2,8), .STORE (8,r 9,r 2,8)⟩,
   ⟨12, .base 0x01213823, .STORE (16,r 18,r 2,8), .STORE (16,r 18,r 2,8)⟩,
   ⟨16, .base 0x01313c23, .STORE (24,r 19,r 2,8), .STORE (24,r 19,r 2,8)⟩,
   ⟨20, .base 0x03413023, .STORE (32,r 20,r 2,8), .STORE (32,r 20,r 2,8)⟩,
   ⟨24, .base 0x03513423, .STORE (40,r 21,r 2,8), .STORE (40,r 21,r 2,8)⟩,
   ⟨28, .base 0x03613823, .STORE (48,r 22,r 2,8), .STORE (48,r 22,r 2,8)⟩,
   ⟨32, .base 0x00050493, .ITYPE (0,r 10,r 9,.ADDI), .ITYPE (0,r 10,r 9,.ADDI)⟩,
   ⟨36, .base 0x5304b903, .LOAD (1328,r 9,r 18,false,8), .LOAD (1328,r 9,r 18,false,8)⟩,
   ⟨40, .base 0x01248933, .RTYPE (r 18,r 9,r 18,.ADD), .RTYPE (r 18,r 9,r 18,.ADD)⟩,
   ⟨44, .base 0x5384b983, .LOAD (1336,r 9,r 19,false,8), .LOAD (1336,r 9,r 19,false,8)⟩,
   ⟨48, .base 0x5504bb03, .LOAD (1360,r 9,r 22,false,8), .LOAD (1360,r 9,r 22,false,8)⟩,
   ⟨52, .base 0x01648b33, .RTYPE (r 22,r 9,r 22,.ADD), .RTYPE (r 22,r 9,r 22,.ADD)⟩,
   ⟨56, .base 0x0a098c63, .BTYPE (184,r 0,r 19,.BEQ), .BTYPE (184,r 0,r 19,.BEQ)⟩,
   ⟨60, .base 0x00093283, .LOAD (0,r 18,r 5,false,8), .LOAD (0,r 18,r 5,false,8)⟩,
   ⟨64, .base 0x0202d293, .SHIFTIOP (32,r 5,r 5,.SRLI), .SHIFTIOP (32,r 5,r 5,.SRLI)⟩,
   ⟨68, .base 0x08028a63, .BTYPE (148,r 0,r 5,.BEQ), .BTYPE (148,r 0,r 5,.BEQ)⟩,
   ⟨72, .base 0x5404ba03, .LOAD (1344,r 9,r 20,false,8), .LOAD (1344,r 9,r 20,false,8)⟩,
   ⟨76, .base 0x01448a33, .RTYPE (r 20,r 9,r 20,.ADD), .RTYPE (r 20,r 9,r 20,.ADD)⟩,
   ⟨80, .base 0x5484ba83, .LOAD (1352,r 9,r 21,false,8), .LOAD (1352,r 9,r 21,false,8)⟩,
   ⟨84, .base 0x060a8863, .BTYPE (112,r 0,r 21,.BEQ), .BTYPE (112,r 0,r 21,.BEQ)⟩,
   ⟨88, .base 0x000a3283, .LOAD (0,r 20,r 5,false,8), .LOAD (0,r 20,r 5,false,8)⟩,
   ⟨92, .base 0x04028c63, .BTYPE (88,r 0,r 5,.BEQ), .BTYPE (88,r 0,r 5,.BEQ)⟩,
   ⟨96, .base 0x008a3283, .LOAD (8,r 20,r 5,false,8), .LOAD (8,r 20,r 5,false,8)⟩,
   ⟨100, .base 0x0022f293, .ITYPE (2,r 5,r 5,.ANDI), .ITYPE (2,r 5,r 5,.ANDI)⟩,
   ⟨104, .base 0x04028663, .BTYPE (76,r 0,r 5,.BEQ), .BTYPE (76,r 0,r 5,.BEQ)⟩,
   ⟨108, .base 0x3984b283, .LOAD (920,r 9,r 5,false,8), .LOAD (920,r 9,r 5,false,8)⟩,
   ⟨112, .base 0x04028263, .BTYPE (68,r 0,r 5,.BEQ), .BTYPE (68,r 0,r 5,.BEQ)⟩,
   ⟨116, .base 0x018b0513, .ITYPE (24,r 22,r 10,.ADDI), .ITYPE (24,r 22,r 10,.ADDI)⟩,
   ⟨120, .base 0x168a0593, .ITYPE (360,r 20,r 11,.ADDI), .ITYPE (360,r 20,r 11,.ADDI)⟩,
   ⟨124, .base 0x3d048613, .ITYPE (976,r 9,r 12,.ADDI), .ITYPE (976,r 9,r 12,.ADDI)⟩,
   ⟨128, .base 0x061000ef, .JAL (2144,r 1), .JAL (2144,r 1)⟩,
   ⟨132, .base 0x020b0513, .ITYPE (32,r 22,r 10,.ADDI), .ITYPE (32,r 22,r 10,.ADDI)⟩,
   ⟨136, .base 0x180a0593, .ITYPE (384,r 20,r 11,.ADDI), .ITYPE (384,r 20,r 11,.ADDI)⟩,
   ⟨140, .base 0x3d048613, .ITYPE (976,r 9,r 12,.ADDI), .ITYPE (976,r 9,r 12,.ADDI)⟩,
   ⟨144, .base 0x051000ef, .JAL (2128,r 1), .JAL (2128,r 1)⟩,
   ⟨148, .base 0x028b0513, .ITYPE (40,r 22,r 10,.ADDI), .ITYPE (40,r 22,r 10,.ADDI)⟩,
   ⟨152, .base 0x1b0a0593, .ITYPE (432,r 20,r 11,.ADDI), .ITYPE (432,r 20,r 11,.ADDI)⟩,
   ⟨156, .base 0x3d048613, .ITYPE (976,r 9,r 12,.ADDI), .ITYPE (976,r 9,r 12,.ADDI)⟩,
   ⟨160, .base 0x041000ef, .JAL (2112,r 1), .JAL (2112,r 1)⟩,
   ⟨164, .base 0x030b0513, .ITYPE (48,r 22,r 10,.ADDI), .ITYPE (48,r 22,r 10,.ADDI)⟩,
   ⟨168, .base 0x1c0a0593, .ITYPE (448,r 20,r 11,.ADDI), .ITYPE (448,r 20,r 11,.ADDI)⟩,
   ⟨172, .base 0x3d048613, .ITYPE (976,r 9,r 12,.ADDI), .ITYPE (976,r 9,r 12,.ADDI)⟩,
   ⟨176, .base 0x031000ef, .JAL (2096,r 1), .JAL (2096,r 1)⟩,
   ⟨180, .base 0x1c8a0a13, .ITYPE (456,r 20,r 20,.ADDI), .ITYPE (456,r 20,r 20,.ADDI)⟩,
   ⟨184, .base 0x040b0b13, .ITYPE (64,r 22,r 22,.ADDI), .ITYPE (64,r 22,r 22,.ADDI)⟩,
   ⟨188, .base 0xfffa8a93, .ITYPE (4095,r 21,r 21,.ADDI), .ITYPE (4095,r 21,r 21,.ADDI)⟩,
   ⟨192, .base 0xf95ff06f, .JAL (2097044,r 0), .JAL (2097044,r 0)⟩,
   ⟨196, .base 0x08090513, .ITYPE (128,r 18,r 10,.ADDI), .ITYPE (128,r 18,r 10,.ADDI)⟩,
   ⟨200, .base 0x40848593, .ITYPE (1032,r 9,r 11,.ADDI), .ITYPE (1032,r 9,r 11,.ADDI)⟩,
   ⟨204, .base 0x3d048613, .ITYPE (976,r 9,r 12,.ADDI), .ITYPE (976,r 9,r 12,.ADDI)⟩,
   ⟨208, .base 0x011000ef, .JAL (2064,r 1), .JAL (2064,r 1)⟩,
   ⟨212, .base 0x0100006f, .JAL (16,r 0), .JAL (16,r 0)⟩,
   ⟨216, .base 0x5484b283, .LOAD (1352,r 9,r 5,false,8), .LOAD (1352,r 9,r 5,false,8)⟩,
   ⟨220, .base 0x00629293, .SHIFTIOP (6,r 5,r 5,.SLLI), .SHIFTIOP (6,r 5,r 5,.SLLI)⟩,
   ⟨224, .base 0x005b0b33, .RTYPE (r 5,r 22,r 22,.ADD), .RTYPE (r 5,r 22,r 22,.ADD)⟩,
   ⟨228, .base 0x0b890913, .ITYPE (184,r 18,r 18,.ADDI), .ITYPE (184,r 18,r 18,.ADDI)⟩,
   ⟨232, .base 0xfff98993, .ITYPE (4095,r 19,r 19,.ADDI), .ITYPE (4095,r 19,r 19,.ADDI)⟩,
   ⟨236, .base 0xf4dff06f, .JAL (2096972,r 0), .JAL (2096972,r 0)⟩,
   ⟨240, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨244, .base 0x03013b03, .LOAD (48,r 2,r 22,false,8), .LOAD (48,r 2,r 22,false,8)⟩,
   ⟨248, .base 0x02813a83, .LOAD (40,r 2,r 21,false,8), .LOAD (40,r 2,r 21,false,8)⟩,
   ⟨252, .base 0x02013a03, .LOAD (32,r 2,r 20,false,8), .LOAD (32,r 2,r 20,false,8)⟩,
   ⟨256, .base 0x01813983, .LOAD (24,r 2,r 19,false,8), .LOAD (24,r 2,r 19,false,8)⟩,
   ⟨260, .base 0x01013903, .LOAD (16,r 2,r 18,false,8), .LOAD (16,r 2,r 18,false,8)⟩,
   ⟨264, .base 0x00813483, .LOAD (8,r 2,r 9,false,8), .LOAD (8,r 2,r 9,false,8)⟩,
   ⟨268, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨272, .base 0x04010113, .ITYPE (64,r 2,r 2,.ADDI), .ITYPE (64,r 2,r 2,.ADDI)⟩,
   ⟨276, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 280

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 9 => s.regs.get? .x9
  | .Regidx 18 => s.regs.get? .x18
  | .Regidx 20 => s.regs.get? .x20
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

def siteAt (index : Fin 70) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 70) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 70) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 70) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 70) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ScoreDecay.RISCV64
