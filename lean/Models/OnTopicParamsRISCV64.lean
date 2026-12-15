import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnTopicParams

noncomputable section

namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfff00293, .ITYPE (-1,r 0,r 5,.ADDI), .ITYPE (-1,r 0,r 5,.ADDI)⟩,
   ⟨4, .base 0x06589463, .BTYPE (104,r 5,r 17,.BNE), .BTYPE (104,r 5,r 17,.BNE)⟩,
   ⟨8, .base 0x1c800293, .ITYPE (456,r 0,r 5,.ADDI), .ITYPE (456,r 0,r 5,.ADDI)⟩,
   ⟨12, .base 0x025702b3, .MUL (r 5,r 14,r 5,⟨.Low,.Signed,.Signed⟩), .MUL (r 5,r 14,r 5,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨16, .base 0x405686b3, .RTYPE (r 5,r 13,r 13,.SUB), .RTYPE (r 5,r 13,r 13,.SUB)⟩,
   ⟨20, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨24, .base 0x06e88863, .BTYPE (112,r 14,r 17,.BEQ), .BTYPE (112,r 14,r 17,.BEQ)⟩,
   ⟨28, .base 0x0006b283, .LOAD (0,r 13,r 5,false,8), .LOAD (0,r 13,r 5,false,8)⟩,
   ⟨32, .base 0x00028863, .BTYPE (16,r 0,r 5,.BEQ), .BTYPE (16,r 0,r 5,.BEQ)⟩,
   ⟨36, .base 0x1c868693, .ITYPE (456,r 13,r 13,.ADDI), .ITYPE (456,r 13,r 13,.ADDI)⟩,
   ⟨40, .base 0x00188893, .ITYPE (1,r 17,r 17,.ADDI), .ITYPE (1,r 17,r 17,.ADDI)⟩,
   ⟨44, .base 0xfedff06f, .JAL (-20,r 0), .JAL (-20,r 0)⟩,
   ⟨48, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨52, .base 0x0056b023, .STORE (0,r 5,r 13,8), .STORE (0,r 5,r 13,8)⟩,
   ⟨56, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨60, .base 0x0056b423, .STORE (8,r 5,r 13,8), .STORE (8,r 5,r 13,8)⟩,
   ⟨64, .base 0x01068693, .ITYPE (16,r 13,r 13,.ADDI), .ITYPE (16,r 13,r 13,.ADDI)⟩,
   ⟨68, .base 0xff880813, .ITYPE (-8,r 16,r 16,.ADDI), .ITYPE (-8,r 16,r 16,.ADDI)⟩,
   ⟨72, .base 0x00000293, .ITYPE (0,r 0,r 5,.ADDI), .ITYPE (0,r 0,r 5,.ADDI)⟩,
   ⟨76, .base 0x1b800313, .ITYPE (440,r 0,r 6,.ADDI), .ITYPE (440,r 0,r 6,.ADDI)⟩,
   ⟨80, .base 0x005803b3, .RTYPE (r 5,r 16,r 7,.ADD), .RTYPE (r 5,r 16,r 7,.ADD)⟩,
   ⟨84, .base 0x0003b383, .LOAD (0,r 7,r 7,false,8), .LOAD (0,r 7,r 7,false,8)⟩,
   ⟨88, .base 0x00568e33, .RTYPE (r 5,r 13,r 28,.ADD), .RTYPE (r 5,r 13,r 28,.ADD)⟩,
   ⟨92, .base 0x007e3023, .STORE (0,r 7,r 28,8), .STORE (0,r 7,r 28,8)⟩,
   ⟨96, .base 0x00828293, .ITYPE (8,r 5,r 5,.ADDI), .ITYPE (8,r 5,r 5,.ADDI)⟩,
   ⟨100, .base 0xfe6296e3, .BTYPE (-20,r 6,r 5,.BNE), .BTYPE (-20,r 6,r 5,.BNE)⟩,
   ⟨104, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨108, .base 0x0086b283, .LOAD (8,r 13,r 5,false,8), .LOAD (8,r 13,r 5,false,8)⟩,
   ⟨112, .base 0x0022e293, .ITYPE (2,r 5,r 5,.ORI), .ITYPE (2,r 5,r 5,.ORI)⟩,
   ⟨116, .base 0x0056b423, .STORE (8,r 5,r 13,8), .STORE (8,r 5,r 13,8)⟩,
   ⟨120, .base 0x01068693, .ITYPE (16,r 13,r 13,.ADDI), .ITYPE (16,r 13,r 13,.ADDI)⟩,
   ⟨124, .base 0xff880813, .ITYPE (-8,r 16,r 16,.ADDI), .ITYPE (-8,r 16,r 16,.ADDI)⟩,
   ⟨128, .base 0x13000293, .ITYPE (304,r 0,r 5,.ADDI), .ITYPE (304,r 0,r 5,.ADDI)⟩,
   ⟨132, .base 0xfc9ff06f, .JAL (-56,r 0), .JAL (-56,r 0)⟩,
   ⟨136, .base 0xfff00893, .ITYPE (-1,r 0,r 17,.ADDI), .ITYPE (-1,r 0,r 17,.ADDI)⟩,
   ⟨140, .base 0x01163023, .STORE (0,r 17,r 12,8), .STORE (0,r 17,r 12,8)⟩,
   ⟨144, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨148, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 152

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 28 => s.regs.get? .x28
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

def siteAt (index : Fin 38) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 38) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 38) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 38) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 38) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.OnTopicParams.RISCV64
