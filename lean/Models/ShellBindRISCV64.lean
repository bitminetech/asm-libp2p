import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev c : BitVec 3 → cregidx := .Cregidx
private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf3010113, .ITYPE (3888, r 2, r 2, .ADDI), .ITYPE (3888, r 2, r 2, .ADDI)⟩,
   ⟨4, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨6, .compressed 0xe426, .C_SDSP (1, r 9), .STORE (8, r 9, r 2, 8)⟩,
   ⟨8, .compressed 0xe84a, .C_SDSP (2, r 18), .STORE (16, r 18, r 2, 8)⟩,
   ⟨10, .compressed 0xec4e, .C_SDSP (3, r 19), .STORE (24, r 19, r 2, 8)⟩,
   ⟨12, .compressed 0xf052, .C_SDSP (4, r 20), .STORE (32, r 20, r 2, 8)⟩,
   ⟨14, .compressed 0xf456, .C_SDSP (5, r 21), .STORE (40, r 21, r 2, 8)⟩,
   ⟨16, .compressed 0xf85a, .C_SDSP (6, r 22), .STORE (48, r 22, r 2, 8)⟩,
   ⟨18, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨20, .compressed 0x892e, .C_MV (r 18, r 11), .RTYPE (r 11, r 0, r 18, .ADD)⟩,
   ⟨22, .compressed 0x89b2, .C_MV (r 19, r 12), .RTYPE (r 12, r 0, r 19, .ADD)⟩,
   ⟨24, .base 0x0009b023, .STORE (0, r 0, r 19, 8), .STORE (0, r 0, r 19, 8)⟩,
   ⟨28, .base 0x0009b423, .STORE (8, r 0, r 19, 8), .STORE (8, r 0, r 19, 8)⟩,
   ⟨32, .base 0x0009b823, .STORE (16, r 0, r 19, 8), .STORE (16, r 0, r 19, 8)⟩,
   ⟨36, .base 0x0009bc23, .STORE (24, r 0, r 19, 8), .STORE (24, r 0, r 19, 8)⟩,
   ⟨40, .base 0x0209b023, .STORE (32, r 0, r 19, 8), .STORE (32, r 0, r 19, 8)⟩,
   ⟨44, .base 0x0209b423, .STORE (40, r 0, r 19, 8), .STORE (40, r 0, r 19, 8)⟩,
   ⟨48, .base 0x0604b283, .LOAD (96, r 9, r 5, false, 8), .LOAD (96, r 9, r 5, false, 8)⟩,
   ⟨52, .compressed 0x4ad9, .C_LI (22, r 21), .ITYPE (22, r 0, r 21, .ADDI)⟩,
   ⟨54, .compressed 0x4311, .C_LI (4, r 6), .ITYPE (4, r 0, r 6, .ADDI)⟩,
   ⟨56, .base 0x1062f763, .BTYPE (270, r 6, r 5, .BGEU), .BTYPE (270, r 6, r 5, .BGEU)⟩,
   ⟨60, .base 0x00093283, .LOAD (0, r 18, r 5, false, 8), .LOAD (0, r 18, r 5, false, 8)⟩,
   ⟨64, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨66, .compressed 0x4319, .C_LI (6, r 6), .ITYPE (6, r 0, r 6, .ADDI)⟩,
   ⟨68, .base 0x00629363, .BTYPE (6, r 6, r 5, .BNE), .BTYPE (6, r 6, r 5, .BNE)⟩,
   ⟨72, .compressed 0x4529, .C_LI (10, r 10), .ITYPE (10, r 0, r 10, .ADDI)⟩,
   ⟨74, .compressed 0x8a2a, .C_MV (r 20, r 10), .RTYPE (r 10, r 0, r 20, .ADD)⟩,
   ⟨76, .base 0x000815b7, .UTYPE (129, r 11, .LUI), .UTYPE (129, r 11, .LUI)⟩,
   ⟨80, .base 0x80258593, .ITYPE (2050, r 11, r 11, .ADDI), .ITYPE (2050, r 11, r 11, .ADDI)⟩,
   ⟨84, .compressed 0x4601, .C_LI (0, r 12), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨86, .base 0x0c600893, .ITYPE (198, r 0, r 17, .ADDI), .ITYPE (198, r 0, r 17, .ADDI)⟩,
   ⟨90, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨94, .base 0x0c054863, .BTYPE (208, r 0, r 10, .BLT), .BTYPE (208, r 0, r 10, .BLT)⟩,
   ⟨98, .compressed 0x8b2a, .C_MV (r 22, r 10), .RTYPE (r 10, r 0, r 22, .ADD)⟩,
   ⟨100, .compressed 0x42a9, .C_LI (10, r 5), .ITYPE (10, r 0, r 5, .ADDI)⟩,
   ⟨102, .base 0x005a1e63, .BTYPE (28, r 5, r 20, .BNE), .BTYPE (28, r 5, r 20, .BNE)⟩,
   ⟨106, .compressed 0x855a, .C_MV (r 10, r 22), .RTYPE (r 22, r 0, r 10, .ADD)⟩,
   ⟨108, .base 0x02900593, .ITYPE (41, r 0, r 11, .ADDI), .ITYPE (41, r 0, r 11, .ADDI)⟩,
   ⟨112, .compressed 0x4669, .C_LI (26, r 12), .ITYPE (26, r 0, r 12, .ADDI)⟩,
   ⟨114, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨116, .compressed 0xe596, .C_SDSP (25, r 5), .STORE (200, r 5, r 2, 8)⟩,
   ⟨118, .compressed 0x01b4, .C_ADDI4SPN (c 5, 50), .ITYPE (200, r 2, r 13, .ADDI)⟩,
   ⟨120, .compressed 0x4711, .C_LI (4, r 14), .ITYPE (4, r 0, r 14, .ADDI)⟩,
   ⟨122, .base 0x0d000893, .ITYPE (208, r 0, r 17, .ADDI), .ITYPE (208, r 0, r 17, .ADDI)⟩,
   ⟨126, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨130, .compressed 0x855a, .C_MV (r 10, r 22), .RTYPE (r 22, r 0, r 10, .ADD)⟩,
   ⟨132, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨134, .compressed 0x4621, .C_LI (8, r 12), .ITYPE (8, r 0, r 12, .ADDI)⟩,
   ⟨136, .base 0x004002b7, .UTYPE (1024, r 5, .LUI), .UTYPE (1024, r 5, .LUI)⟩,
   ⟨140, .compressed 0xe596, .C_SDSP (25, r 5), .STORE (200, r 5, r 2, 8)⟩,
   ⟨142, .compressed 0x01b4, .C_ADDI4SPN (c 5, 50), .ITYPE (200, r 2, r 13, .ADDI)⟩,
   ⟨144, .compressed 0x4711, .C_LI (4, r 14), .ITYPE (4, r 0, r 14, .ADDI)⟩,
   ⟨146, .base 0x0d000893, .ITYPE (208, r 0, r 17, .ADDI), .ITYPE (208, r 0, r 17, .ADDI)⟩,
   ⟨150, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨154, .compressed 0x855a, .C_MV (r 10, r 22), .RTYPE (r 22, r 0, r 10, .ADD)⟩,
   ⟨156, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨158, .compressed 0x461d, .C_LI (7, r 12), .ITYPE (7, r 0, r 12, .ADDI)⟩,
   ⟨160, .base 0x004002b7, .UTYPE (1024, r 5, .LUI), .UTYPE (1024, r 5, .LUI)⟩,
   ⟨164, .compressed 0xe596, .C_SDSP (25, r 5), .STORE (200, r 5, r 2, 8)⟩,
   ⟨166, .compressed 0x01b4, .C_ADDI4SPN (c 5, 50), .ITYPE (200, r 2, r 13, .ADDI)⟩,
   ⟨168, .compressed 0x4711, .C_LI (4, r 14), .ITYPE (4, r 0, r 14, .ADDI)⟩,
   ⟨170, .base 0x0d000893, .ITYPE (208, r 0, r 17, .ADDI), .ITYPE (208, r 0, r 17, .ADDI)⟩,
   ⟨174, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨178, .base 0x00090513, .ITYPE (0, r 18, r 10, .ADDI), .ITYPE (0, r 18, r 10, .ADDI)⟩,
   ⟨182, .base 0x04010593, .ITYPE (64, r 2, r 11, .ADDI), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨186, .base 0x0c010613, .ITYPE (192, r 2, r 12, .ADDI), .ITYPE (192, r 2, r 12, .ADDI)⟩,
   ⟨190, .base 0x863ff0ef, .JAL (2095202, r 1), .JAL (2095202, r 1)⟩,
   ⟨194, .base 0x000b0513, .ITYPE (0, r 22, r 10, .ADDI), .ITYPE (0, r 22, r 10, .ADDI)⟩,
   ⟨198, .base 0x04010593, .ITYPE (64, r 2, r 11, .ADDI), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨202, .base 0x0c013603, .LOAD (192, r 2, r 12, false, 8), .LOAD (192, r 2, r 12, false, 8)⟩,
   ⟨206, .base 0x0c800893, .ITYPE (200, r 0, r 17, .ADDI), .ITYPE (200, r 0, r 17, .ADDI)⟩,
   ⟨210, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨214, .base 0x06054063, .BTYPE (96, r 0, r 10, .BLT), .BTYPE (96, r 0, r 10, .BLT)⟩,
   ⟨218, .base 0x08000293, .ITYPE (128, r 0, r 5, .ADDI), .ITYPE (128, r 0, r 5, .ADDI)⟩,
   ⟨222, .base 0x0c513023, .STORE (192, r 5, r 2, 8), .STORE (192, r 5, r 2, 8)⟩,
   ⟨226, .base 0x000b0513, .ITYPE (0, r 22, r 10, .ADDI), .ITYPE (0, r 22, r 10, .ADDI)⟩,
   ⟨230, .base 0x04010593, .ITYPE (64, r 2, r 11, .ADDI), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨234, .base 0x0c010613, .ITYPE (192, r 2, r 12, .ADDI), .ITYPE (192, r 2, r 12, .ADDI)⟩,
   ⟨238, .base 0x0cc00893, .ITYPE (204, r 0, r 17, .ADDI), .ITYPE (204, r 0, r 17, .ADDI)⟩,
   ⟨242, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨246, .base 0x04054063, .BTYPE (64, r 0, r 10, .BLT), .BTYPE (64, r 0, r 10, .BLT)⟩,
   ⟨250, .base 0x04010513, .ITYPE (64, r 2, r 10, .ADDI), .ITYPE (64, r 2, r 10, .ADDI)⟩,
   ⟨254, .base 0x0c010593, .ITYPE (192, r 2, r 11, .ADDI), .ITYPE (192, r 2, r 11, .ADDI)⟩,
   ⟨258, .base 0x01098613, .ITYPE (16, r 19, r 12, .ADDI), .ITYPE (16, r 19, r 12, .ADDI)⟩,
   ⟨262, .base 0x88bff0ef, .JAL (2095242, r 1), .JAL (2095242, r 1)⟩,
   ⟨266, .base 0x0604b283, .LOAD (96, r 9, r 5, false, 8), .LOAD (96, r 9, r 5, false, 8)⟩,
   ⟨270, .base 0x0059b423, .STORE (8, r 5, r 19, 8), .STORE (8, r 5, r 19, 8)⟩,
   ⟨274, .base 0x06848313, .ITYPE (104, r 9, r 6, .ADDI), .ITYPE (104, r 9, r 6, .ADDI)⟩,
   ⟨278, .base 0x00329393, .SHIFTIOP (3, r 5, r 7, .SLLI), .SHIFTIOP (3, r 5, r 7, .SLLI)⟩,
   ⟨282, .base 0x00730333, .RTYPE (r 7, r 6, r 6, .ADD), .RTYPE (r 7, r 6, r 6, .ADD)⟩,
   ⟨286, .base 0x01633023, .STORE (0, r 22, r 6, 8), .STORE (0, r 22, r 6, 8)⟩,
   ⟨290, .base 0x00128293, .ITYPE (1, r 5, r 5, .ADDI), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨294, .base 0x0654b023, .STORE (96, r 5, r 9, 8), .STORE (96, r 5, r 9, 8)⟩,
   ⟨298, .base 0x0200006f, .JAL (32, r 0), .JAL (32, r 0)⟩,
   ⟨302, .base 0x40a00ab3, .RTYPE (r 10, r 0, r 21, .SUB), .RTYPE (r 10, r 0, r 21, .SUB)⟩,
   ⟨306, .base 0x0140006f, .JAL (20, r 0), .JAL (20, r 0)⟩,
   ⟨310, .base 0x40a00ab3, .RTYPE (r 10, r 0, r 21, .SUB), .RTYPE (r 10, r 0, r 21, .SUB)⟩,
   ⟨314, .base 0x000b0513, .ITYPE (0, r 22, r 10, .ADDI), .ITYPE (0, r 22, r 10, .ADDI)⟩,
   ⟨318, .base 0x03900893, .ITYPE (57, r 0, r 17, .ADDI), .ITYPE (57, r 0, r 17, .ADDI)⟩,
   ⟨322, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨326, .base 0x0159b023, .STORE (0, r 21, r 19, 8), .STORE (0, r 21, r 19, 8)⟩,
   ⟨330, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨334, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨336, .compressed 0x64a2, .C_LDSP (1, r 9), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨338, .compressed 0x6942, .C_LDSP (2, r 18), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨340, .compressed 0x69e2, .C_LDSP (3, r 19), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨342, .compressed 0x7a02, .C_LDSP (4, r 20), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨344, .compressed 0x7aa2, .C_LDSP (5, r 21), .LOAD (40, r 2, r 21, false, 8)⟩,
   ⟨346, .compressed 0x7b42, .C_LDSP (6, r 22), .LOAD (48, r 2, r 22, false, 8)⟩,
   ⟨348, .base 0x0d010113, .ITYPE (208, r 2, r 2, .ADDI), .ITYPE (208, r 2, r 2, .ADDI)⟩,
   ⟨352, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def executeScalar : instruction → SailM ExecutionResult
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

def expand : instruction → Option ExecutionResult
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | inst => Libp2p.ShellAddress.RISCV64.expand inst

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

def executableExtent : Nat := 356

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
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 9 => s.regs.get? .x9
  | .Regidx 18 => s.regs.get? .x18
  | .Regidx 19 => s.regs.get? .x19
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

def siteAt (index : Fin 111) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 111) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 111) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 111) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 111) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellBind.RISCV64
