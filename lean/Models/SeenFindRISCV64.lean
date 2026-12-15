import Models.IdxFindRISCV64Contract
import Reference.SeenFind

noncomputable section

namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private def mul (b a dest : BitVec 5) : instruction :=
  .MUL (r b,r a,r dest,{ result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

def sites : List Site :=
  [⟨0, .compressed 0x1101, .C_ADDI (-32, r 2), .ITYPE (-32,r 2,r 2,.ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0,r 1), .STORE (0,r 1,r 2,8)⟩,
   ⟨4, .compressed 0xe42e, .C_SDSP (1,r 11), .STORE (8,r 11,r 2,8)⟩,
   ⟨6, .compressed 0xe832, .C_SDSP (2,r 12), .STORE (16,r 12,r 2,8)⟩,
   ⟨8, .base 0xf89ff0ef, .JAL (-120,r 1), .JAL (-120,r 1)⟩,
   ⟨12, .compressed 0x65a2, .C_LDSP (1,r 11), .LOAD (8,r 2,r 11,false,8)⟩,
   ⟨14, .compressed 0x6642, .C_LDSP (2,r 12), .LOAD (16,r 2,r 12,false,8)⟩,
   ⟨16, .base 0x00063283, .LOAD (0,r 12,r 5,false,8), .LOAD (0,r 12,r 5,false,8)⟩,
   ⟨20, .base 0x0185b303, .LOAD (24,r 11,r 6,false,8), .LOAD (24,r 11,r 6,false,8)⟩,
   ⟨24, .base 0x02530333, mul 5 6 6, mul 5 6 6⟩,
   ⟨28, .base 0x0105b383, .LOAD (16,r 11,r 7,false,8), .LOAD (16,r 11,r 7,false,8)⟩,
   ⟨32, .compressed 0x931e, .C_ADD (r 6,r 7), .RTYPE (r 7,r 6,r 6,.ADD)⟩,
   ⟨34, .compressed 0x0285, .C_ADDI (1,r 5), .ITYPE (1,r 5,r 5,.ADDI)⟩,
   ⟨36, .base 0x005032b3, .RTYPE (r 5,r 0,r 5,.SLTU), .RTYPE (r 5,r 0,r 5,.SLTU)⟩,
   ⟨40, .base 0x02530333, mul 5 6 6, mul 5 6 6⟩,
   ⟨44, .base 0x00663023, .STORE (0,r 6,r 12,8), .STORE (0,r 6,r 12,8)⟩,
   ⟨48, .compressed 0x6082, .C_LDSP (0,r 1), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨50, .compressed 0x6105, .C_ADDI16SP 2, .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨52, .compressed 0x8082, .C_JR (r 1), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 56

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := IdxFind.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 5 => s.regs.get? .x5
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

def siteAt (index : Fin 19) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 19) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 19) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 19) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 19) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.SeenFind.RISCV64
