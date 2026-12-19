import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GossipPeerDown

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfc010113, .ITYPE (4032,r 2,r 2,.ADDI), .ITYPE (4032,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x02113c23, .STORE (56,r 1,r 2,8), .STORE (56,r 1,r 2,8)⟩,
   ⟨8, .base 0x00858293, .ITYPE (8,r 11,r 5,.ADDI), .ITYPE (8,r 11,r 5,.ADDI)⟩,
   ⟨12, .base 0x00513423, .STORE (8,r 5,r 2,8), .STORE (8,r 5,r 2,8)⟩,
   ⟨16, .base 0x39850293, .ITYPE (920,r 10,r 5,.ADDI), .ITYPE (920,r 10,r 5,.ADDI)⟩,
   ⟨20, .base 0x00513823, .STORE (16,r 5,r 2,8), .STORE (16,r 5,r 2,8)⟩,
   ⟨24, .base 0x0105b283, .LOAD (16,r 11,r 5,false,8), .LOAD (16,r 11,r 5,false,8)⟩,
   ⟨28, .base 0x00513c23, .STORE (24,r 5,r 2,8), .STORE (24,r 5,r 2,8)⟩,
   ⟨32, .base 0x0185b283, .LOAD (24,r 11,r 5,false,8), .LOAD (24,r 11,r 5,false,8)⟩,
   ⟨36, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨40, .base 0x02513023, .STORE (32,r 5,r 2,8), .STORE (32,r 5,r 2,8)⟩,
   ⟨44, .base 0x0205b283, .LOAD (32,r 11,r 5,false,8), .LOAD (32,r 11,r 5,false,8)⟩,
   ⟨48, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨52, .base 0x02513423, .STORE (40,r 5,r 2,8), .STORE (40,r 5,r 2,8)⟩,
   ⟨56, .base 0xb58ff0ef, .JAL (2093912,r 1), .JAL (2093912,r 1)⟩,
   ⟨60, .base 0x01813283, .LOAD (24,r 2,r 5,false,8), .LOAD (24,r 2,r 5,false,8)⟩,
   ⟨64, .base 0x08028e63, .BTYPE (156,r 0,r 5,.BEQ), .BTYPE (156,r 0,r 5,.BEQ)⟩,
   ⟨68, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨72, .base 0x02813583, .LOAD (40,r 2,r 11,false,8), .LOAD (40,r 2,r 11,false,8)⟩,
   ⟨76, .base 0x0005b283, .LOAD (0,r 11,r 5,false,8), .LOAD (0,r 11,r 5,false,8)⟩,
   ⟨80, .base 0x06028663, .BTYPE (108,r 0,r 5,.BEQ), .BTYPE (108,r 0,r 5,.BEQ)⟩,
   ⟨84, .base 0x00053283, .LOAD (0,r 10,r 5,false,8), .LOAD (0,r 10,r 5,false,8)⟩,
   ⟨88, .base 0x0022f293, .ITYPE (2,r 5,r 5,.ANDI), .ITYPE (2,r 5,r 5,.ANDI)⟩,
   ⟨92, .base 0x00028c63, .BTYPE (24,r 0,r 5,.BEQ), .BTYPE (24,r 0,r 5,.BEQ)⟩,
   ⟨96, .base 0x00813603, .LOAD (8,r 2,r 12,false,8), .LOAD (8,r 2,r 12,false,8)⟩,
   ⟨100, .base 0x01013683, .LOAD (16,r 2,r 13,false,8), .LOAD (16,r 2,r 13,false,8)⟩,
   ⟨104, .base 0x618010ef, .JAL (5656,r 1), .JAL (5656,r 1)⟩,
   ⟨108, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨112, .base 0x02813583, .LOAD (40,r 2,r 11,false,8), .LOAD (40,r 2,r 11,false,8)⟩,
   ⟨116, .base 0x00053283, .LOAD (0,r 10,r 5,false,8), .LOAD (0,r 10,r 5,false,8)⟩,
   ⟨120, .base 0x0012f313, .ITYPE (1,r 5,r 6,.ANDI), .ITYPE (1,r 5,r 6,.ANDI)⟩,
   ⟨124, .base 0x1385b383, .LOAD (312,r 11,r 7,false,8), .LOAD (312,r 11,r 7,false,8)⟩,
   ⟨128, .base 0x406383b3, .RTYPE (r 6,r 7,r 7,.SUB), .RTYPE (r 6,r 7,r 7,.SUB)⟩,
   ⟨132, .base 0x1275bc23, .STORE (312,r 7,r 11,8), .STORE (312,r 7,r 11,8)⟩,
   ⟨136, .base 0x0022d293, .SHIFTIOP (2,r 5,r 5,.SRLI), .SHIFTIOP (2,r 5,r 5,.SRLI)⟩,
   ⟨140, .base 0x0012f313, .ITYPE (1,r 5,r 6,.ANDI), .ITYPE (1,r 5,r 6,.ANDI)⟩,
   ⟨144, .base 0x1285be03, .LOAD (296,r 11,r 28,false,8), .LOAD (296,r 11,r 28,false,8)⟩,
   ⟨148, .base 0x406e0e33, .RTYPE (r 6,r 28,r 28,.SUB), .RTYPE (r 6,r 28,r 28,.SUB)⟩,
   ⟨152, .base 0x13c5b423, .STORE (296,r 28,r 11,8), .STORE (296,r 28,r 11,8)⟩,
   ⟨156, .base 0x00053023, .STORE (0,r 0,r 10,8), .STORE (0,r 0,r 10,8)⟩,
   ⟨160, .base 0x0085b283, .LOAD (8,r 11,r 5,false,8), .LOAD (8,r 11,r 5,false,8)⟩,
   ⟨164, .base 0x1205b303, .LOAD (288,r 11,r 6,false,8), .LOAD (288,r 11,r 6,false,8)⟩,
   ⟨168, .base 0x0072e2b3, .RTYPE (r 7,r 5,r 5,.OR), .RTYPE (r 7,r 5,r 5,.OR)⟩,
   ⟨172, .base 0x0062e2b3, .RTYPE (r 6,r 5,r 5,.OR), .RTYPE (r 6,r 5,r 5,.OR)⟩,
   ⟨176, .base 0x01c2e2b3, .RTYPE (r 28,r 5,r 5,.OR), .RTYPE (r 28,r 5,r 5,.OR)⟩,
   ⟨180, .base 0x00029463, .BTYPE (8,r 0,r 5,.BNE), .BTYPE (8,r 0,r 5,.BNE)⟩,
   ⟨184, .base 0x0005b023, .STORE (0,r 0,r 11,8), .STORE (0,r 0,r 11,8)⟩,
   ⟨188, .base 0x04050513, .ITYPE (64,r 10,r 10,.ADDI), .ITYPE (64,r 10,r 10,.ADDI)⟩,
   ⟨192, .base 0x1c858593, .ITYPE (456,r 11,r 11,.ADDI), .ITYPE (456,r 11,r 11,.ADDI)⟩,
   ⟨196, .base 0x02a13023, .STORE (32,r 10,r 2,8), .STORE (32,r 10,r 2,8)⟩,
   ⟨200, .base 0x02b13423, .STORE (40,r 11,r 2,8), .STORE (40,r 11,r 2,8)⟩,
   ⟨204, .base 0x01813283, .LOAD (24,r 2,r 5,false,8), .LOAD (24,r 2,r 5,false,8)⟩,
   ⟨208, .base 0xfff28293, .ITYPE (4095,r 5,r 5,.ADDI), .ITYPE (4095,r 5,r 5,.ADDI)⟩,
   ⟨212, .base 0x00513c23, .STORE (24,r 5,r 2,8), .STORE (24,r 5,r 2,8)⟩,
   ⟨216, .base 0xf65ff06f, .JAL (2096996,r 0), .JAL (2096996,r 0)⟩,
   ⟨220, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨224, .base 0x03813083, .LOAD (56,r 2,r 1,false,8), .LOAD (56,r 2,r 1,false,8)⟩,
   ⟨228, .base 0x04010113, .ITYPE (64,r 2,r 2,.ADDI), .ITYPE (64,r 2,r 2,.ADDI)⟩,
   ⟨232, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xfc010113,0x02113c23,0x00858293,0x00513423,0x39850293,0x00513823,0x0105b283,0x00513c23,0x0185b283,0x005502b3,0x02513023,0x0205b283,0x005502b3,0x02513423,0xb58ff0ef,0x01813283,0x08028e63,0x02013503,0x02813583,0x0005b283,0x06028663,0x00053283,0x0022f293,0x00028c63,0x00813603,0x01013683,0x618010ef,0x02013503,0x02813583,0x00053283,0x0012f313,0x1385b383,0x406383b3,0x1275bc23,0x0022d293,0x0012f313,0x1285be03,0x406e0e33,0x13c5b423,0x00053023,0x0085b283,0x1205b303,0x0072e2b3,0x0062e2b3,0x01c2e2b3,0x00029463,0x0005b023,0x04050513,0x1c858593,0x02a13023,0x02b13423,0x01813283,0xfff28293,0x00513c23,0xf65ff06f,0x00000513,0x03813083,0x04010113,0x00008067]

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

def executableExtent : Nat := 236

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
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

def siteAt (index : Fin 59) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 59) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 59) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 59) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 59) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.GossipPeerDown.RISCV64
