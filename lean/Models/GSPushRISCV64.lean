import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GSPush

noncomputable section

namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xff010113, .ITYPE (-16,r 2,r 2,.ADDI), .ITYPE (-16,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x0085b283, .LOAD (8,r 11,r 5,false,8), .LOAD (8,r 11,r 5,false,8)⟩,
   ⟨12, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨16, .base 0x0002b303, .LOAD (0,r 5,r 6,false,8), .LOAD (0,r 5,r 6,false,8)⟩,
   ⟨20, .base 0x02035313, .SHIFTIOP (32,r 6,r 6,.SRLI), .SHIFTIOP (32,r 6,r 6,.SRLI)⟩,
   ⟨24, .base 0x00100393, .ITYPE (1,r 0,r 7,.ADDI), .ITYPE (1,r 0,r 7,.ADDI)⟩,
   ⟨28, .base 0x06731e63, .BTYPE (124,r 7,r 6,.BNE), .BTYPE (124,r 7,r 6,.BNE)⟩,
   ⟨32, .base 0x0482b303, .LOAD (72,r 5,r 6,false,8), .LOAD (72,r 5,r 6,false,8)⟩,
   ⟨36, .base 0x00237313, .ITYPE (2,r 6,r 6,.ANDI), .ITYPE (2,r 6,r 6,.ANDI)⟩,
   ⟨40, .base 0x06030863, .BTYPE (112,r 0,r 6,.BEQ), .BTYPE (112,r 0,r 6,.BEQ)⟩,
   ⟨44, .base 0x0502b303, .LOAD (80,r 5,r 6,false,8), .LOAD (80,r 5,r 6,false,8)⟩,
   ⟨48, .base 0xfff00393, .ITYPE (-1,r 0,r 7,.ADDI), .ITYPE (-1,r 0,r 7,.ADDI)⟩,
   ⟨52, .base 0x06730263, .BTYPE (100,r 7,r 6,.BEQ), .BTYPE (100,r 7,r 6,.BEQ)⟩,
   ⟨56, .base 0x52053e03, .LOAD (1312,r 10,r 28,false,8), .LOAD (1312,r 10,r 28,false,8)⟩,
   ⟨60, .base 0x17000e93, .ITYPE (368,r 0,r 29,.ADDI), .ITYPE (368,r 0,r 29,.ADDI)⟩,
   ⟨64, .base 0x03d30333, .MUL (r 29, r 6, r 6, ⟨.Low, .Signed, .Signed⟩), .MUL (r 29, r 6, r 6, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨68, .base 0x006e0e33, .RTYPE (r 6,r 28,r 28,.ADD), .RTYPE (r 6,r 28,r 28,.ADD)⟩,
   ⟨72, .base 0x01c50e33, .RTYPE (r 28,r 10,r 28,.ADD), .RTYPE (r 28,r 10,r 28,.ADD)⟩,
   ⟨76, .base 0x068e3e83, .LOAD (104,r 28,r 29,false,8), .LOAD (104,r 28,r 29,false,8)⟩,
   ⟨80, .base 0x2d053f03, .LOAD (720,r 10,r 30,false,8), .LOAD (720,r 10,r 30,false,8)⟩,
   ⟨84, .base 0x05df6263, .BTYPE (68,r 29,r 30,.BLTU), .BTYPE (68,r 29,r 30,.BLTU)⟩,
   ⟨88, .base 0x0005bf03, .LOAD (0,r 11,r 30,false,8), .LOAD (0,r 11,r 30,false,8)⟩,
   ⟨92, .base 0x01e50fb3, .RTYPE (r 30,r 10,r 31,.ADD), .RTYPE (r 30,r 10,r 31,.ADD)⟩,
   ⟨96, .base 0x008fbf83, .LOAD (8,r 31,r 31,false,8), .LOAD (8,r 31,r 31,false,8)⟩,
   ⟨100, .base 0x01fe8eb3, .RTYPE (r 31,r 29,r 29,.ADD), .RTYPE (r 31,r 29,r 29,.ADD)⟩,
   ⟨104, .base 0x060e3283, .LOAD (96,r 28,r 5,false,8), .LOAD (96,r 28,r 5,false,8)⟩,
   ⟨108, .base 0x00728663, .BTYPE (12,r 7,r 5,.BEQ), .BTYPE (12,r 7,r 5,.BEQ)⟩,
   ⟨112, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨116, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨120, .base 0x058e0293, .ITYPE (88,r 28,r 5,.ADDI), .ITYPE (88,r 28,r 5,.ADDI)⟩,
   ⟨124, .base 0x01e2b023, .STORE (0,r 30,r 5,8), .STORE (0,r 30,r 5,8)⟩,
   ⟨128, .base 0x07ee3023, .STORE (96,r 30,r 28,8), .STORE (96,r 30,r 28,8)⟩,
   ⟨132, .base 0x07de3423, .STORE (104,r 29,r 28,8), .STORE (104,r 29,r 28,8)⟩,
   ⟨136, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨140, .base 0x0055b423, .STORE (8,r 5,r 11,8), .STORE (8,r 5,r 11,8)⟩,
   ⟨144, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨148, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨152, .base 0x0005b423, .STORE (8,r 0,r 11,8), .STORE (8,r 0,r 11,8)⟩,
   ⟨156, .base 0xf84f60ef, .JAL (-39036,r 1), .JAL (-39036,r 1)⟩,
   ⟨160, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨164, .base 0x01010113, .ITYPE (16,r 2,r 2,.ADDI), .ITYPE (16,r 2,r 2,.ADDI)⟩,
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
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 28 => s.regs.get? .x28
  | .Regidx 31 => s.regs.get? .x31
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

end Libp2p.GSPush.RISCV64
