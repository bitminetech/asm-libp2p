import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnPartialScore

noncomputable section

namespace Libp2p.OnPartialScore.RISCV64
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
   ⟨16, .base 0x1105b683, .LOAD (272,r 11,r 13,false,8), .LOAD (272,r 11,r 13,false,8)⟩,
   ⟨20, .base 0x02069713, .SHIFTIOP (32,r 13,r 14,.SLLI), .SHIFTIOP (32,r 13,r 14,.SLLI)⟩,
   ⟨24, .base 0x02075713, .SHIFTIOP (32,r 14,r 14,.SRLI), .SHIFTIOP (32,r 14,r 14,.SRLI)⟩,
   ⟨28, .base 0x53853783, .LOAD (1336,r 10,r 15,false,8), .LOAD (1336,r 10,r 15,false,8)⟩,
   ⟨32, .base 0x06f77863, .BTYPE (112,r 15,r 14,.BGEU), .BTYPE (112,r 15,r 14,.BGEU)⟩,
   ⟨36, .base 0x0b800793, .ITYPE (184,r 0,r 15,.ADDI), .ITYPE (184,r 0,r 15,.ADDI)⟩,
   ⟨40, .base 0x02f707b3, .MUL (r 15,r 14,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 14,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨44, .base 0x53053803, .LOAD (1328,r 10,r 16,false,8), .LOAD (1328,r 10,r 16,false,8)⟩,
   ⟨48, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨52, .base 0x00f507b3, .RTYPE (r 15,r 10,r 15,.ADD), .RTYPE (r 15,r 10,r 15,.ADD)⟩,
   ⟨56, .base 0x0007b783, .LOAD (0,r 15,r 15,false,8), .LOAD (0,r 15,r 15,false,8)⟩,
   ⟨60, .base 0x0206d693, .SHIFTIOP (32,r 13,r 13,.SRLI), .SHIFTIOP (32,r 13,r 13,.SRLI)⟩,
   ⟨64, .base 0x00100813, .ITYPE (1,r 0,r 16,.ADDI), .ITYPE (1,r 0,r 16,.ADDI)⟩,
   ⟨68, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨72, .base 0x010686b3, .RTYPE (r 16,r 13,r 13,.ADD), .RTYPE (r 16,r 13,r 13,.ADD)⟩,
   ⟨76, .base 0x04d79263, .BTYPE (68,r 13,r 15,.BNE), .BTYPE (68,r 13,r 15,.BNE)⟩,
   ⟨80, .base 0x02e13423, .STORE (40,r 14,r 2,8), .STORE (40,r 14,r 2,8)⟩,
   ⟨84, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨88, .base 0xa98f80ef, .JAL (2065048,r 1), .JAL (2065048,r 1)⟩,
   ⟨92, .base 0x03013683, .LOAD (48,r 2,r 13,false,8), .LOAD (48,r 2,r 13,false,8)⟩,
   ⟨96, .base 0xfff00713, .ITYPE (4095,r 0,r 14,.ADDI), .ITYPE (4095,r 0,r 14,.ADDI)⟩,
   ⟨100, .base 0x02e68663, .BTYPE (44,r 14,r 13,.BEQ), .BTYPE (44,r 14,r 13,.BEQ)⟩,
   ⟨104, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨108, .base 0x01813683, .LOAD (24,r 2,r 13,false,8), .LOAD (24,r 2,r 13,false,8)⟩,
   ⟨112, .base 0x1186b683, .LOAD (280,r 13,r 13,false,8), .LOAD (280,r 13,r 13,false,8)⟩,
   ⟨116, .base 0x00100713, .ITYPE (1,r 0,r 14,.ADDI), .ITYPE (1,r 0,r 14,.ADDI)⟩,
   ⟨120, .base 0x02e13c23, .STORE (56,r 14,r 2,8), .STORE (56,r 14,r 2,8)⟩,
   ⟨124, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨128, .base 0x00e69663, .BTYPE (12,r 14,r 13,.BNE), .BTYPE (12,r 14,r 13,.BNE)⟩,
   ⟨132, .base 0xf6cfd0ef, .JAL (2086764,r 1), .JAL (2086764,r 1)⟩,
   ⟨136, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨140, .base 0x514000ef, .JAL (1300,r 1), .JAL (1300,r 1)⟩,
   ⟨144, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨148, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨152, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨156, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 160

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

def siteAt (index : Fin 40) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 40) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 40) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 40) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 40) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.OnPartialScore.RISCV64
