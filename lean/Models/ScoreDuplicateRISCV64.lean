import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ScoreDuplicate

noncomputable section

namespace Libp2p.ScoreDuplicate.RISCV64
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
   ⟨16, .base 0x0185b683, .LOAD (24,r 11,r 13,false,8), .LOAD (24,r 11,r 13,false,8)⟩,
   ⟨20, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨24, .base 0x0306b703, .LOAD (48,r 13,r 14,false,8), .LOAD (48,r 13,r 14,false,8)⟩,
   ⟨28, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨32, .base 0x0406b803, .LOAD (64,r 13,r 16,false,8), .LOAD (64,r 13,r 16,false,8)⟩,
   ⟨36, .base 0x06070e63, .BTYPE (124,r 0,r 14,.BEQ), .BTYPE (124,r 0,r 14,.BEQ)⟩,
   ⟨40, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨44, .base 0x02085813, .SHIFTIOP (32,r 16,r 16,.SRLI), .SHIFTIOP (32,r 16,r 16,.SRLI)⟩,
   ⟨48, .base 0x00200893, .ITYPE (2,r 0,r 17,.ADDI), .ITYPE (2,r 0,r 17,.ADDI)⟩,
   ⟨52, .base 0x05170863, .BTYPE (80,r 17,r 14,.BEQ), .BTYPE (80,r 17,r 14,.BEQ)⟩,
   ⟨56, .base 0x00100893, .ITYPE (1,r 0,r 17,.ADDI), .ITYPE (1,r 0,r 17,.ADDI)⟩,
   ⟨60, .base 0x09171e63, .BTYPE (156,r 17,r 14,.BNE), .BTYPE (156,r 17,r 14,.BNE)⟩,
   ⟨64, .base 0x1c800893, .ITYPE (456,r 0,r 17,.ADDI), .ITYPE (456,r 0,r 17,.ADDI)⟩,
   ⟨68, .base 0x031808b3, .MUL (r 17,r 16,r 17,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 16,r 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨72, .base 0x54053703, .LOAD (1344,r 10,r 14,false,8), .LOAD (1344,r 10,r 14,false,8)⟩,
   ⟨76, .base 0x00e888b3, .RTYPE (r 14,r 17,r 17,.ADD), .RTYPE (r 14,r 17,r 17,.ADD)⟩,
   ⟨80, .base 0x011508b3, .RTYPE (r 17,r 10,r 17,.ADD), .RTYPE (r 17,r 10,r 17,.ADD)⟩,
   ⟨84, .base 0x1a08b883, .LOAD (416,r 17,r 17,false,8), .LOAD (416,r 17,r 17,false,8)⟩,
   ⟨88, .base 0x0205b703, .LOAD (32,r 11,r 14,false,8), .LOAD (32,r 11,r 14,false,8)⟩,
   ⟨92, .base 0x0386b683, .LOAD (56,r 13,r 13,false,8), .LOAD (56,r 13,r 13,false,8)⟩,
   ⟨96, .base 0x40d70733, .RTYPE (r 13,r 14,r 14,.SUB), .RTYPE (r 13,r 14,r 14,.SUB)⟩,
   ⟨100, .base 0x06e8ea63, .BTYPE (116,r 14,r 17,.BLTU), .BTYPE (116,r 14,r 17,.BLTU)⟩,
   ⟨104, .base 0x02f13423, .STORE (40,r 15,r 2,8), .STORE (40,r 15,r 2,8)⟩,
   ⟨108, .base 0x03013823, .STORE (48,r 16,r 2,8), .STORE (48,r 16,r 2,8)⟩,
   ⟨112, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨116, .base 0x02e13c23, .STORE (56,r 14,r 2,8), .STORE (56,r 14,r 2,8)⟩,
   ⟨120, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨124, .base 0xde5ff0ef, .JAL (2096612,r 1), .JAL (2096612,r 1)⟩,
   ⟨128, .base 0x0580006f, .JAL (88,r 0), .JAL (88,r 0)⟩,
   ⟨132, .base 0x02f13423, .STORE (40,r 15,r 2,8), .STORE (40,r 15,r 2,8)⟩,
   ⟨136, .base 0x03013823, .STORE (48,r 16,r 2,8), .STORE (48,r 16,r 2,8)⟩,
   ⟨140, .base 0x00100713, .ITYPE (1,r 0,r 14,.ADDI), .ITYPE (1,r 0,r 14,.ADDI)⟩,
   ⟨144, .base 0x02e13c23, .STORE (56,r 14,r 2,8), .STORE (56,r 14,r 2,8)⟩,
   ⟨148, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨152, .base 0x379020ef, .JAL (11128,r 1), .JAL (11128,r 1)⟩,
   ⟨156, .base 0x03c0006f, .JAL (60,r 0), .JAL (60,r 0)⟩,
   ⟨160, .base 0x0105b883, .LOAD (16,r 11,r 17,false,8), .LOAD (16,r 11,r 17,false,8)⟩,
   ⟨164, .base 0x02089a63, .BTYPE (52,r 0,r 17,.BNE), .BTYPE (52,r 0,r 17,.BNE)⟩,
   ⟨168, .base 0x0085b883, .LOAD (8,r 11,r 17,false,8), .LOAD (8,r 11,r 17,false,8)⟩,
   ⟨172, .base 0x00c00713, .ITYPE (12,r 0,r 14,.ADDI), .ITYPE (12,r 0,r 14,.ADDI)⟩,
   ⟨176, .base 0x02e8f463, .BTYPE (40,r 14,r 17,.BGEU), .BTYPE (40,r 14,r 17,.BGEU)⟩,
   ⟨180, .base 0x00189893, .SHIFTIOP (1,r 17,r 17,.SLLI), .SHIFTIOP (1,r 17,r 17,.SLLI)⟩,
   ⟨184, .base 0x011688b3, .RTYPE (r 17,r 13,r 17,.ADD), .RTYPE (r 17,r 13,r 17,.ADD)⟩,
   ⟨188, .base 0x04f88423, .STORE (72,r 15,r 17,1), .STORE (72,r 15,r 17,1)⟩,
   ⟨192, .base 0x0087d793, .SHIFTIOP (8,r 15,r 15,.SRLI), .SHIFTIOP (8,r 15,r 15,.SRLI)⟩,
   ⟨196, .base 0x04f884a3, .STORE (73,r 15,r 17,1), .STORE (73,r 15,r 17,1)⟩,
   ⟨200, .base 0x00100713, .ITYPE (1,r 0,r 14,.ADDI), .ITYPE (1,r 0,r 14,.ADDI)⟩,
   ⟨204, .base 0x02071713, .SHIFTIOP (32,r 14,r 14,.SLLI), .SHIFTIOP (32,r 14,r 14,.SLLI)⟩,
   ⟨208, .base 0x00e80833, .RTYPE (r 14,r 16,r 16,.ADD), .RTYPE (r 14,r 16,r 16,.ADD)⟩,
   ⟨212, .base 0x0506b023, .STORE (64,r 16,r 13,8), .STORE (64,r 16,r 13,8)⟩,
   ⟨216, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨220, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨224, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨228, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 232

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

def siteAt (index : Fin 58) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 58) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 58) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 58) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 58) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ScoreDuplicate.RISCV64
