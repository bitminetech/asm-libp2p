import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0005b683, .LOAD (0, r 11, r 13, false, 8), .LOAD (0, r 11, r 13, false, 8)⟩,
   ⟨4, .base 0x0085b703, .LOAD (8, r 11, r 14, false, 8), .LOAD (8, r 11, r 14, false, 8)⟩,
   ⟨8, .base 0x0105b783, .LOAD (16, r 11, r 15, false, 8), .LOAD (16, r 11, r 15, false, 8)⟩,
   ⟨12, .base 0x02000813, .ITYPE (32, r 0, r 16, .ADDI), .ITYPE (32, r 0, r 16, .ADDI)⟩,
   ⟨16, .base 0x00f70733, .RTYPE (r 15, r 14, r 14, .ADD), .RTYPE (r 15, r 14, r 14, .ADD)⟩,
   ⟨20, .base 0x40e686b3, .RTYPE (r 14, r 13, r 13, .SUB), .RTYPE (r 14, r 13, r 13, .SUB)⟩,
   ⟨24, .base 0x0506ea63, .BTYPE (84, r 16, r 13, .BLTU), .BTYPE (84, r 16, r 13, .BLTU)⟩,
   ⟨28, .base 0x00853883, .LOAD (8, r 10, r 17, false, 8), .LOAD (8, r 10, r 17, false, 8)⟩,
   ⟨32, .base 0x00063603, .LOAD (0, r 12, r 12, false, 8), .LOAD (0, r 12, r 12, false, 8)⟩,
   ⟨36, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨40, .base 0x00e58733, .RTYPE (r 14, r 11, r 14, .ADD), .RTYPE (r 14, r 11, r 14, .ADD)⟩,
   ⟨44, .base 0x010787b3, .RTYPE (r 16, r 15, r 15, .ADD), .RTYPE (r 16, r 15, r 15, .ADD)⟩,
   ⟨48, .base 0x00f5b823, .STORE (16, r 15, r 11, 8), .STORE (16, r 15, r 11, 8)⟩,
   ⟨52, .base 0x01073023, .STORE (0, r 16, r 14, 8), .STORE (0, r 16, r 14, 8)⟩,
   ⟨56, .base 0x00600813, .ITYPE (6, r 0, r 16, .ADDI), .ITYPE (6, r 0, r 16, .ADDI)⟩,
   ⟨60, .base 0x01073423, .STORE (8, r 16, r 14, 8), .STORE (8, r 16, r 14, 8)⟩,
   ⟨64, .base 0x01173823, .STORE (16, r 17, r 14, 8), .STORE (16, r 17, r 14, 8)⟩,
   ⟨68, .base 0x00c73c23, .STORE (24, r 12, r 14, 8), .STORE (24, r 12, r 14, 8)⟩,
   ⟨72, .base 0xfff00813, .ITYPE (4095, r 0, r 16, .ADDI), .ITYPE (4095, r 0, r 16, .ADDI)⟩,
   ⟨76, .base 0x01053023, .STORE (0, r 16, r 10, 8), .STORE (0, r 16, r 10, 8)⟩,
   ⟨80, .base 0x00053823, .STORE (16, r 0, r 10, 8), .STORE (16, r 0, r 10, 8)⟩,
   ⟨84, .base 0x00053c23, .STORE (24, r 0, r 10, 8), .STORE (24, r 0, r 10, 8)⟩,
   ⟨88, .base 0x00028513, .ITYPE (0, r 5, r 10, .ADDI), .ITYPE (0, r 5, r 10, .ADDI)⟩,
   ⟨92, .base 0x03900893, .ITYPE (57, r 0, r 17, .ADDI), .ITYPE (57, r 0, r 17, .ADDI)⟩,
   ⟨96, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨100, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨104, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩,
   ⟨108, .base 0x00100513, .ITYPE (1, r 0, r 10, .ADDI), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨112, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def executeScalar : instruction → SailM ExecutionResult
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

def executeLeaf := executeScalar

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

def executableExtent : Nat := 116

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

/-- Fetch granules and optional data address observed at one instruction. -/
structure Observation where
  pc : BitVec 64
  granules : List (BitVec 64 × Nat)
  data : Option (BitVec 64 × Nat)

def granulesAt (pc : BitVec 64) (encoding : Encoding) : List (BitVec 64 × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 14 => s.regs.get? .x14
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

def siteAt (index : Fin 29) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 29) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 29) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 29) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 29) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellDrop.RISCV64
