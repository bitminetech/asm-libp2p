import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.FanoutList

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfa010113, .ITYPE (4000,r 2,r 2,.ADDI), .ITYPE (4000,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x04113c23, .STORE (88,r 1,r 2,8), .STORE (88,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13023, .STORE (0,r 10,r 2,8), .STORE (0,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13423, .STORE (8,r 11,r 2,8), .STORE (8,r 11,r 2,8)⟩,
   ⟨16, .base 0x00c13823, .STORE (16,r 12,r 2,8), .STORE (16,r 12,r 2,8)⟩,
   ⟨20, .base 0x00d13c23, .STORE (24,r 13,r 2,8), .STORE (24,r 13,r 2,8)⟩,
   ⟨24, .base 0x02e13023, .STORE (32,r 14,r 2,8), .STORE (32,r 14,r 2,8)⟩,
   ⟨28, .base 0x02f13423, .STORE (40,r 15,r 2,8), .STORE (40,r 15,r 2,8)⟩,
   ⟨32, .base 0x00063283, .LOAD (0,r 12,r 5,false,8), .LOAD (0,r 12,r 5,false,8)⟩,
   ⟨36, .base 0x02513823, .STORE (48,r 5,r 2,8), .STORE (48,r 5,r 2,8)⟩,
   ⟨40, .base 0x01063283, .LOAD (16,r 12,r 5,false,8), .LOAD (16,r 12,r 5,false,8)⟩,
   ⟨44, .base 0x02513c23, .STORE (56,r 5,r 2,8), .STORE (56,r 5,r 2,8)⟩,
   ⟨48, .base 0x02863283, .LOAD (40,r 12,r 5,false,8), .LOAD (40,r 12,r 5,false,8)⟩,
   ⟨52, .base 0x12573823, .STORE (304,r 5,r 14,8), .STORE (304,r 5,r 14,8)⟩,
   ⟨56, .base 0x12873283, .LOAD (296,r 14,r 5,false,8), .LOAD (296,r 14,r 5,false,8)⟩,
   ⟨60, .base 0x08029463, .BTYPE (136,r 0,r 5,.BNE), .BTYPE (136,r 0,r 5,.BNE)⟩,
   ⟨64, .base 0x00063823, .STORE (16,r 0,r 12,8), .STORE (16,r 0,r 12,8)⟩,
   ⟨68, .base 0xe8cff0ef, .JAL (2094732,r 1), .JAL (2094732,r 1)⟩,
   ⟨72, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨76, .base 0x01813503, .LOAD (24,r 2,r 10,false,8), .LOAD (24,r 2,r 10,false,8)⟩,
   ⟨80, .base 0x0005b283, .LOAD (0,r 11,r 5,false,8), .LOAD (0,r 11,r 5,false,8)⟩,
   ⟨84, .base 0x04013023, .STORE (64,r 0,r 2,8), .STORE (64,r 0,r 2,8)⟩,
   ⟨88, .base 0x04513423, .STORE (72,r 5,r 2,8), .STORE (72,r 5,r 2,8)⟩,
   ⟨92, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨96, .base 0x02813603, .LOAD (40,r 2,r 12,false,8), .LOAD (40,r 2,r 12,false,8)⟩,
   ⟨100, .base 0xbdcf40ef, .JAL (2048988,r 1), .JAL (2048988,r 1)⟩,
   ⟨104, .base 0x00013503, .LOAD (0,r 2,r 10,false,8), .LOAD (0,r 2,r 10,false,8)⟩,
   ⟨108, .base 0x00813583, .LOAD (8,r 2,r 11,false,8), .LOAD (8,r 2,r 11,false,8)⟩,
   ⟨112, .base 0x01013603, .LOAD (16,r 2,r 12,false,8), .LOAD (16,r 2,r 12,false,8)⟩,
   ⟨116, .base 0x01813683, .LOAD (24,r 2,r 13,false,8), .LOAD (24,r 2,r 13,false,8)⟩,
   ⟨120, .base 0x02013703, .LOAD (32,r 2,r 14,false,8), .LOAD (32,r 2,r 14,false,8)⟩,
   ⟨124, .base 0x03813783, .LOAD (56,r 2,r 15,false,8), .LOAD (56,r 2,r 15,false,8)⟩,
   ⟨128, .base 0x04813283, .LOAD (72,r 2,r 5,false,8), .LOAD (72,r 2,r 5,false,8)⟩,
   ⟨132, .base 0x00f2f463, .BTYPE (8,r 15,r 5,.BGEU), .BTYPE (8,r 15,r 5,.BGEU)⟩,
   ⟨136, .base 0x00028793, .ITYPE (0,r 5,r 15,.ADDI), .ITYPE (0,r 5,r 15,.ADDI)⟩,
   ⟨140, .base 0x12f73423, .STORE (296,r 15,r 14,8), .STORE (296,r 15,r 14,8)⟩,
   ⟨144, .base 0x00863703, .LOAD (8,r 12,r 14,false,8), .LOAD (8,r 12,r 14,false,8)⟩,
   ⟨148, .base 0x00000293, .ITYPE (0,r 0,r 5,.ADDI), .ITYPE (0,r 0,r 5,.ADDI)⟩,
   ⟨152, .base 0x02f2f663, .BTYPE (44,r 15,r 5,.BGEU), .BTYPE (44,r 15,r 5,.BGEU)⟩,
   ⟨156, .base 0x00229313, .SHIFTIOP (2,r 5,r 6,.SLLI), .SHIFTIOP (2,r 5,r 6,.SLLI)⟩,
   ⟨160, .base 0x00668333, .RTYPE (r 6,r 13,r 6,.ADD), .RTYPE (r 6,r 13,r 6,.ADD)⟩,
   ⟨164, .base 0x00036303, .LOAD (0,r 6,r 6,true,4), .LOAD (0,r 6,r 6,true,4)⟩,
   ⟨168, .base 0x02e30333, .MUL (r 14,r 6,r 6,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 6,r 6,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨172, .base 0x00658333, .RTYPE (r 6,r 11,r 6,.ADD), .RTYPE (r 6,r 11,r 6,.ADD)⟩,
   ⟨176, .base 0x00033383, .LOAD (0,r 6,r 7,false,8), .LOAD (0,r 6,r 7,false,8)⟩,
   ⟨180, .base 0x0043e393, .ITYPE (4,r 7,r 7,.ORI), .ITYPE (4,r 7,r 7,.ORI)⟩,
   ⟨184, .base 0x00733023, .STORE (0,r 7,r 6,8), .STORE (0,r 7,r 6,8)⟩,
   ⟨188, .base 0x00128293, .ITYPE (1,r 5,r 5,.ADDI), .ITYPE (1,r 5,r 5,.ADDI)⟩,
   ⟨192, .base 0xfd9ff06f, .JAL (2097112,r 0), .JAL (2097112,r 0)⟩,
   ⟨196, .base 0x03013283, .LOAD (48,r 2,r 5,false,8), .LOAD (48,r 2,r 5,false,8)⟩,
   ⟨200, .base 0x00563023, .STORE (0,r 5,r 12,8), .STORE (0,r 5,r 12,8)⟩,
   ⟨204, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨208, .base 0x00563823, .STORE (16,r 5,r 12,8), .STORE (16,r 5,r 12,8)⟩,
   ⟨212, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨216, .base 0x03429293, .SHIFTIOP (52,r 5,r 5,.SLLI), .SHIFTIOP (52,r 5,r 5,.SLLI)⟩,
   ⟨220, .base 0x02563023, .STORE (32,r 5,r 12,8), .STORE (32,r 5,r 12,8)⟩,
   ⟨224, .base 0xdf0ff0ef, .JAL (2094576,r 1), .JAL (2094576,r 1)⟩,
   ⟨228, .base 0x05813083, .LOAD (88,r 2,r 1,false,8), .LOAD (88,r 2,r 1,false,8)⟩,
   ⟨232, .base 0x06010113, .ITYPE (96,r 2,r 2,.ADDI), .ITYPE (96,r 2,r 2,.ADDI)⟩,
   ⟨236, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xfa010113,0x04113c23,0x00a13023,0x00b13423,0x00c13823,0x00d13c23,0x02e13023,0x02f13423,0x00063283,0x02513823,0x01063283,0x02513c23,0x02863283,0x12573823,0x12873283,0x08029463,0x00063823,0xe8cff0ef,0x01013583,0x01813503,0x0005b283,0x04013023,0x04513423,0x04010593,0x02813603,0xbdcf40ef,0x00013503,0x00813583,0x01013603,0x01813683,0x02013703,0x03813783,0x04813283,0x00f2f463,0x00028793,0x12f73423,0x00863703,0x00000293,0x02f2f663,0x00229313,0x00668333,0x00036303,0x02e30333,0x00658333,0x00033383,0x0043e393,0x00733023,0x00128293,0xfd9ff06f,0x03013283,0x00563023,0x00400293,0x00563823,0xfff00293,0x03429293,0x02563023,0xdf0ff0ef,0x05813083,0x06010113,0x00008067]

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

def executableExtent : Nat := 240

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 14 => s.regs.get? .x14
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

def siteAt (index : Fin 60) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 60) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 60) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 60) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 60) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.FanoutList.RISCV64
