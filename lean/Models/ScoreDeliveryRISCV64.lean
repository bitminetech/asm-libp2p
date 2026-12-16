import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ScoreDelivery

noncomputable section

namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0085b603, .LOAD (8,r 11,r 12,false,8), .LOAD (8,r 11,r 12,false,8)⟩,
   ⟨4, .base 0x39853683, .LOAD (920,r 10,r 13,false,8), .LOAD (920,r 10,r 13,false,8)⟩,
   ⟨8, .base 0x02068663, .BTYPE (44,r 0,r 13,.BEQ), .BTYPE (44,r 0,r 13,.BEQ)⟩,
   ⟨12, .base 0x54053683, .LOAD (1344,r 10,r 13,false,8), .LOAD (1344,r 10,r 13,false,8)⟩,
   ⟨16, .base 0x1c800713, .ITYPE (456,r 0,r 14,.ADDI), .ITYPE (456,r 0,r 14,.ADDI)⟩,
   ⟨20, .base 0x02e60733, .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨24, .base 0x00d706b3, .RTYPE (r 13,r 14,r 13,.ADD), .RTYPE (r 13,r 14,r 13,.ADD)⟩,
   ⟨28, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨32, .base 0x0006b703, .LOAD (0,r 13,r 14,false,8), .LOAD (0,r 13,r 14,false,8)⟩,
   ⟨36, .base 0x00070863, .BTYPE (16,r 0,r 14,.BEQ), .BTYPE (16,r 0,r 14,.BEQ)⟩,
   ⟨40, .base 0x0086b703, .LOAD (8,r 13,r 14,false,8), .LOAD (8,r 13,r 14,false,8)⟩,
   ⟨44, .base 0x00277713, .ITYPE (2,r 14,r 14,.ANDI), .ITYPE (2,r 14,r 14,.ANDI)⟩,
   ⟨48, .base 0x00071663, .BTYPE (12,r 0,r 14,.BNE), .BTYPE (12,r 0,r 14,.BNE)⟩,
   ⟨52, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨56, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨60, .base 0x00068813, .ITYPE (0,r 13,r 16,.ADDI), .ITYPE (0,r 13,r 16,.ADDI)⟩,
   ⟨64, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨68, .base 0x54853703, .LOAD (1352,r 10,r 14,false,8), .LOAD (1352,r 10,r 14,false,8)⟩,
   ⟨72, .base 0x02e686b3, .MUL (r 14,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨76, .base 0x00c68633, .RTYPE (r 12,r 13,r 12,.ADD), .RTYPE (r 12,r 13,r 12,.ADD)⟩,
   ⟨80, .base 0x55053683, .LOAD (1360,r 10,r 13,false,8), .LOAD (1360,r 10,r 13,false,8)⟩,
   ⟨84, .base 0x04000713, .ITYPE (64,r 0,r 14,.ADDI), .ITYPE (64,r 0,r 14,.ADDI)⟩,
   ⟨88, .base 0x02e60733, .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨92, .base 0x00d706b3, .RTYPE (r 13,r 14,r 13,.ADD), .RTYPE (r 13,r 14,r 13,.ADD)⟩,
   ⟨96, .base 0x00d50533, .RTYPE (r 13,r 10,r 10,.ADD), .RTYPE (r 13,r 10,r 10,.ADD)⟩,
   ⟨100, .base 0x0105b603, .LOAD (16,r 11,r 12,false,8), .LOAD (16,r 11,r 12,false,8)⟩,
   ⟨104, .base 0x00053683, .LOAD (0,r 10,r 13,false,8), .LOAD (0,r 10,r 13,false,8)⟩,
   ⟨108, .base 0x0026f693, .ITYPE (2,r 13,r 13,.ANDI), .ITYPE (2,r 13,r 13,.ANDI)⟩,
   ⟨112, .base 0xfc010113, .ITYPE (4032,r 2,r 2,.ADDI), .ITYPE (4032,r 2,r 2,.ADDI)⟩,
   ⟨116, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨120, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨124, .base 0x01013823, .STORE (16,r 16,r 2,8), .STORE (16,r 16,r 2,8)⟩,
   ⟨128, .base 0x00d13c23, .STORE (24,r 13,r 2,8), .STORE (24,r 13,r 2,8)⟩,
   ⟨132, .base 0x00100713, .ITYPE (1,r 0,r 14,.ADDI), .ITYPE (1,r 0,r 14,.ADDI)⟩,
   ⟨136, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨140, .base 0x08060263, .BTYPE (132,r 0,r 12,.BEQ), .BTYPE (132,r 0,r 12,.BEQ)⟩,
   ⟨144, .base 0x01850513, .ITYPE (24,r 10,r 10,.ADDI), .ITYPE (24,r 10,r 10,.ADDI)⟩,
   ⟨148, .base 0x17083683, .LOAD (368,r 16,r 13,false,8), .LOAD (368,r 16,r 13,false,8)⟩,
   ⟨152, .base 0x02a13023, .STORE (32,r 10,r 2,8), .STORE (32,r 10,r 2,8)⟩,
   ⟨156, .base 0x02d13423, .STORE (40,r 13,r 2,8), .STORE (40,r 13,r 2,8)⟩,
   ⟨160, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨164, .base 0xdedff0ef, .JAL (2096620,r 1), .JAL (2096620,r 1)⟩,
   ⟨168, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨172, .base 0x02813683, .LOAD (40,r 2,r 13,false,8), .LOAD (40,r 2,r 13,false,8)⟩,
   ⟨176, .base 0x00053703, .LOAD (0,r 10,r 14,false,8), .LOAD (0,r 10,r 14,false,8)⟩,
   ⟨180, .base 0xfff00793, .ITYPE (4095,r 0,r 15,.ADDI), .ITYPE (4095,r 0,r 15,.ADDI)⟩,
   ⟨184, .base 0x03579793, .SHIFTIOP (53,r 15,r 15,.SLLI), .SHIFTIOP (53,r 15,r 15,.SLLI)⟩,
   ⟨188, .base 0x00169813, .SHIFTIOP (1,r 13,r 16,.SLLI), .SHIFTIOP (1,r 13,r 16,.SLLI)⟩,
   ⟨192, .base 0x0307e863, .BTYPE (48,r 16,r 15,.BLTU), .BTYPE (48,r 16,r 15,.BLTU)⟩,
   ⟨196, .base 0x00171813, .SHIFTIOP (1,r 14,r 16,.SLLI), .SHIFTIOP (1,r 14,r 16,.SLLI)⟩,
   ⟨200, .base 0x0507e463, .BTYPE (72,r 16,r 15,.BLTU), .BTYPE (72,r 16,r 15,.BLTU)⟩,
   ⟨204, .base 0x43f6d793, .SHIFTIOP (63,r 13,r 15,.SRAI), .SHIFTIOP (63,r 13,r 15,.SRAI)⟩,
   ⟨208, .base 0x0017d793, .SHIFTIOP (1,r 15,r 15,.SRLI), .SHIFTIOP (1,r 15,r 15,.SRLI)⟩,
   ⟨212, .base 0x00f6c7b3, .RTYPE (r 15,r 13,r 15,.XOR), .RTYPE (r 15,r 13,r 15,.XOR)⟩,
   ⟨216, .base 0x43f75813, .SHIFTIOP (63,r 14,r 16,.SRAI), .SHIFTIOP (63,r 14,r 16,.SRAI)⟩,
   ⟨220, .base 0x00185813, .SHIFTIOP (1,r 16,r 16,.SRLI), .SHIFTIOP (1,r 16,r 16,.SRLI)⟩,
   ⟨224, .base 0x01074833, .RTYPE (r 16,r 14,r 16,.XOR), .RTYPE (r 16,r 14,r 16,.XOR)⟩,
   ⟨228, .base 0x0307d663, .BTYPE (44,r 16,r 15,.BGE), .BTYPE (44,r 16,r 15,.BGE)⟩,
   ⟨232, .base 0x00d53023, .STORE (0,r 13,r 10,8), .STORE (0,r 13,r 10,8)⟩,
   ⟨236, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨240, .base 0x00c69793, .SHIFTIOP (12,r 13,r 15,.SLLI), .SHIFTIOP (12,r 13,r 15,.SLLI)⟩,
   ⟨244, .base 0x0007c663, .BTYPE (12,r 0,r 15,.BLT), .BTYPE (12,r 0,r 15,.BLT)⟩,
   ⟨248, .base 0x01000613, .ITYPE (16,r 0,r 12,.ADDI), .ITYPE (16,r 0,r 12,.ADDI)⟩,
   ⟨252, .base 0x00162073, .CSRReg (1,r 12,r 0,.CSRRS), .CSRReg (1,r 12,r 0,.CSRRS)⟩,
   ⟨256, .base 0x000016b7, .UTYPE (1,r 13,.LUI), .UTYPE (1,r 13,.LUI)⟩,
   ⟨260, .base 0xfff68693, .ITYPE (4095,r 13,r 13,.ADDI), .ITYPE (4095,r 13,r 13,.ADDI)⟩,
   ⟨264, .base 0x03369693, .SHIFTIOP (51,r 13,r 13,.SLLI), .SHIFTIOP (51,r 13,r 13,.SLLI)⟩,
   ⟨268, .base 0x00d53023, .STORE (0,r 13,r 10,8), .STORE (0,r 13,r 10,8)⟩,
   ⟨272, .base 0x01813683, .LOAD (24,r 2,r 13,false,8), .LOAD (24,r 2,r 13,false,8)⟩,
   ⟨276, .base 0x00068e63, .BTYPE (28,r 0,r 13,.BEQ), .BTYPE (28,r 0,r 13,.BEQ)⟩,
   ⟨280, .base 0x00013c23, .STORE (24,r 0,r 2,8), .STORE (24,r 0,r 2,8)⟩,
   ⟨284, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨288, .base 0x01013803, .LOAD (16,r 2,r 16,false,8), .LOAD (16,r 2,r 16,false,8)⟩,
   ⟨292, .base 0x02050513, .ITYPE (32,r 10,r 10,.ADDI), .ITYPE (32,r 10,r 10,.ADDI)⟩,
   ⟨296, .base 0x19083683, .LOAD (400,r 16,r 13,false,8), .LOAD (400,r 16,r 13,false,8)⟩,
   ⟨300, .base 0xf6dff06f, .JAL (2097004,r 0), .JAL (2097004,r 0)⟩,
   ⟨304, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨308, .base 0x04010113, .ITYPE (64,r 2,r 2,.ADDI), .ITYPE (64,r 2,r 2,.ADDI)⟩,
   ⟨312, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨316, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

/-- Compute bytes without compiling the Sail instruction sum type, whose CSR
    constructor tag exceeds the Lean runtime limit. -/
def words : List (BitVec 32) :=
  [0x0085b603, 0x39853683, 0x02068663, 0x54053683, 0x1c800713, 0x02e60733,
   0x00d706b3, 0x00d506b3, 0x0006b703, 0x00070863, 0x0086b703, 0x00277713,
   0x00071663, 0x00000513, 0x00008067, 0x00068813, 0x0005b683, 0x54853703,
   0x02e686b3, 0x00c68633, 0x55053683, 0x04000713, 0x02e60733, 0x00d706b3,
   0x00d50533, 0x0105b603, 0x00053683, 0x0026f693, 0xfc010113, 0x00113023,
   0x00a13423, 0x01013823, 0x00d13c23, 0x00100713, 0x02e13823, 0x08060263,
   0x01850513, 0x17083683, 0x02a13023, 0x02d13423, 0x03010593, 0xdedff0ef,
   0x02013503, 0x02813683, 0x00053703, 0xfff00793, 0x03579793, 0x00169813,
   0x0307e863, 0x00171813, 0x0507e463, 0x43f6d793, 0x0017d793, 0x00f6c7b3,
   0x43f75813, 0x00185813, 0x01074833, 0x0307d663, 0x00d53023, 0x0240006f,
   0x00c69793, 0x0007c663, 0x01000613, 0x00162073, 0x000016b7, 0xfff68693,
   0x03369693, 0x00d53023, 0x01813683, 0x00068e63, 0x00013c23, 0x00813503,
   0x01013803, 0x02050513, 0x19083683, 0xf6dff06f, 0x00013083, 0x04010113,
   0x00000513, 0x00008067]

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

def executableExtent : Nat := 320

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 16 => s.regs.get? .x16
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

def siteAt (index : Fin 80) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 80) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 80) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 80) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 80) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ScoreDelivery.RISCV64
