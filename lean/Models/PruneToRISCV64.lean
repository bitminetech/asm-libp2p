import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.PruneTo

noncomputable section

namespace Libp2p.PruneTo.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf9010113, .ITYPE (3984,r 2,r 2,.ADDI), .ITYPE (3984,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x0005b603, .LOAD (0,r 11,r 12,false,8), .LOAD (0,r 11,r 12,false,8)⟩,
   ⟨16, .base 0x0085b683, .LOAD (8,r 11,r 13,false,8), .LOAD (8,r 11,r 13,false,8)⟩,
   ⟨20, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨24, .base 0x54853783, .LOAD (1352,r 10,r 15,false,8), .LOAD (1352,r 10,r 15,false,8)⟩,
   ⟨28, .base 0x02f607b3, .MUL (r 15,r 12,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 12,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨32, .base 0x00d787b3, .RTYPE (r 13,r 15,r 15,.ADD), .RTYPE (r 13,r 15,r 15,.ADD)⟩,
   ⟨36, .base 0x04000813, .ITYPE (64,r 0,r 16,.ADDI), .ITYPE (64,r 0,r 16,.ADDI)⟩,
   ⟨40, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨44, .base 0x55053803, .LOAD (1360,r 10,r 16,false,8), .LOAD (1360,r 10,r 16,false,8)⟩,
   ⟨48, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨52, .base 0x00f507b3, .RTYPE (r 15,r 10,r 15,.ADD), .RTYPE (r 15,r 10,r 15,.ADD)⟩,
   ⟨56, .base 0x0b800813, .ITYPE (184,r 0,r 16,.ADDI), .ITYPE (184,r 0,r 16,.ADDI)⟩,
   ⟨60, .base 0x03060633, .MUL (r 16,r 12,r 12,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 12,r 12,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨64, .base 0x53053803, .LOAD (1328,r 10,r 16,false,8), .LOAD (1328,r 10,r 16,false,8)⟩,
   ⟨68, .base 0x01060833, .RTYPE (r 16,r 12,r 16,.ADD), .RTYPE (r 16,r 12,r 16,.ADD)⟩,
   ⟨72, .base 0x1c800893, .ITYPE (456,r 0,r 17,.ADDI), .ITYPE (456,r 0,r 17,.ADDI)⟩,
   ⟨76, .base 0x031686b3, .MUL (r 17,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨80, .base 0x54053883, .LOAD (1344,r 10,r 17,false,8), .LOAD (1344,r 10,r 17,false,8)⟩,
   ⟨84, .base 0x011688b3, .RTYPE (r 17,r 13,r 17,.ADD), .RTYPE (r 17,r 13,r 17,.ADD)⟩,
   ⟨88, .base 0x0185b283, .LOAD (24,r 11,r 5,false,8), .LOAD (24,r 11,r 5,false,8)⟩,
   ⟨92, .base 0x0107b603, .LOAD (16,r 15,r 12,false,8), .LOAD (16,r 15,r 12,false,8)⟩,
   ⟨96, .base 0x00570733, .RTYPE (r 5,r 14,r 14,.ADD), .RTYPE (r 5,r 14,r 14,.ADD)⟩,
   ⟨100, .base 0x00c736b3, .RTYPE (r 12,r 14,r 13,.SLTU), .RTYPE (r 12,r 14,r 13,.SLTU)⟩,
   ⟨104, .base 0x40d006b3, .RTYPE (r 13,r 0,r 13,.SUB), .RTYPE (r 13,r 0,r 13,.SUB)⟩,
   ⟨108, .base 0x00e64633, .RTYPE (r 14,r 12,r 12,.XOR), .RTYPE (r 14,r 12,r 12,.XOR)⟩,
   ⟨112, .base 0x00d67633, .RTYPE (r 13,r 12,r 12,.AND), .RTYPE (r 13,r 12,r 12,.AND)⟩,
   ⟨116, .base 0x00e64633, .RTYPE (r 14,r 12,r 12,.XOR), .RTYPE (r 14,r 12,r 12,.XOR)⟩,
   ⟨120, .base 0x00c7b823, .STORE (16,r 12,r 15,8), .STORE (16,r 12,r 15,8)⟩,
   ⟨124, .base 0x05013423, .STORE (72,r 16,r 2,8), .STORE (72,r 16,r 2,8)⟩,
   ⟨128, .base 0x05113823, .STORE (80,r 17,r 2,8), .STORE (80,r 17,r 2,8)⟩,
   ⟨132, .base 0x00513c23, .STORE (24,r 5,r 2,8), .STORE (24,r 5,r 2,8)⟩,
   ⟨136, .base 0x01810513, .ITYPE (24,r 2,r 10,.ADDI), .ITYPE (24,r 2,r 10,.ADDI)⟩,
   ⟨140, .base 0x06010593, .ITYPE (96,r 2,r 11,.ADDI), .ITYPE (96,r 2,r 11,.ADDI)⟩,
   ⟨144, .base 0xf31ff0ef, .JAL (2096944,r 1), .JAL (2096944,r 1)⟩,
   ⟨148, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨152, .base 0x02010593, .ITYPE (32,r 2,r 11,.ADDI), .ITYPE (32,r 2,r 11,.ADDI)⟩,
   ⟨156, .base 0xbf5fe0ef, .JAL (2092020,r 1), .JAL (2092020,r 1)⟩,
   ⟨160, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨164, .base 0x07010113, .ITYPE (112,r 2,r 2,.ADDI), .ITYPE (112,r 2,r 2,.ADDI)⟩,
   ⟨168, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 172

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 15 => s.regs.get? .x15
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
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

def siteAt (index : Fin 43) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 43) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 43) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 43) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 43) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.PruneTo.RISCV64
