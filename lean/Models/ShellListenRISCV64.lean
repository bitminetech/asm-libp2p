import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellListen.RISCV64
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
   ⟨44, .base 0x0204b283, .LOAD (32, r 9, r 5, false, 8), .LOAD (32, r 9, r 5, false, 8)⟩,
   ⟨48, .compressed 0x4ad9, .C_LI (22, r 21), .ITYPE (22, r 0, r 21, .ADDI)⟩,
   ⟨50, .compressed 0x4311, .C_LI (4, r 6), .ITYPE (4, r 0, r 6, .ADDI)⟩,
   ⟨52, .base 0x1062f263, .BTYPE (260, r 6, r 5, .BGEU), .BTYPE (260, r 6, r 5, .BGEU)⟩,
   ⟨56, .base 0x00093283, .LOAD (0, r 18, r 5, false, 8), .LOAD (0, r 18, r 5, false, 8)⟩,
   ⟨60, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨62, .compressed 0x4319, .C_LI (6, r 6), .ITYPE (6, r 0, r 6, .ADDI)⟩,
   ⟨64, .base 0x00629363, .BTYPE (6, r 6, r 5, .BNE), .BTYPE (6, r 6, r 5, .BNE)⟩,
   ⟨68, .compressed 0x4529, .C_LI (10, r 10), .ITYPE (10, r 0, r 10, .ADDI)⟩,
   ⟨70, .compressed 0x8a2a, .C_MV (r 20, r 10), .RTYPE (r 10, r 0, r 20, .ADD)⟩,
   ⟨72, .base 0x000815b7, .UTYPE (129, r 11, .LUI), .UTYPE (129, r 11, .LUI)⟩,
   ⟨76, .base 0x80158593, .ITYPE (2049, r 11, r 11, .ADDI), .ITYPE (2049, r 11, r 11, .ADDI)⟩,
   ⟨80, .compressed 0x4601, .C_LI (0, r 12), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨82, .base 0x0c600893, .ITYPE (198, r 0, r 17, .ADDI), .ITYPE (198, r 0, r 17, .ADDI)⟩,
   ⟨86, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨90, .base 0x0c054363, .BTYPE (198, r 0, r 10, .BLT), .BTYPE (198, r 0, r 10, .BLT)⟩,
   ⟨94, .compressed 0x8b2a, .C_MV (r 22, r 10), .RTYPE (r 10, r 0, r 22, .ADD)⟩,
   ⟨96, .compressed 0x855a, .C_MV (r 10, r 22), .RTYPE (r 22, r 0, r 10, .ADD)⟩,
   ⟨98, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨100, .compressed 0x4609, .C_LI (2, r 12), .ITYPE (2, r 0, r 12, .ADDI)⟩,
   ⟨102, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨104, .compressed 0xe596, .C_SDSP (25, r 5), .STORE (200, r 5, r 2, 8)⟩,
   ⟨106, .compressed 0x01b4, .C_ADDI4SPN (c 5, 50), .ITYPE (200, r 2, r 13, .ADDI)⟩,
   ⟨108, .compressed 0x4711, .C_LI (4, r 14), .ITYPE (4, r 0, r 14, .ADDI)⟩,
   ⟨110, .base 0x0d000893, .ITYPE (208, r 0, r 17, .ADDI), .ITYPE (208, r 0, r 17, .ADDI)⟩,
   ⟨114, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨118, .compressed 0x42a9, .C_LI (10, r 5), .ITYPE (10, r 0, r 5, .ADDI)⟩,
   ⟨120, .base 0x005a1e63, .BTYPE (28, r 5, r 20, .BNE), .BTYPE (28, r 5, r 20, .BNE)⟩,
   ⟨124, .compressed 0x855a, .C_MV (r 10, r 22), .RTYPE (r 22, r 0, r 10, .ADD)⟩,
   ⟨126, .base 0x02900593, .ITYPE (41, r 0, r 11, .ADDI), .ITYPE (41, r 0, r 11, .ADDI)⟩,
   ⟨130, .compressed 0x4669, .C_LI (26, r 12), .ITYPE (26, r 0, r 12, .ADDI)⟩,
   ⟨132, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨134, .compressed 0xe596, .C_SDSP (25, r 5), .STORE (200, r 5, r 2, 8)⟩,
   ⟨136, .compressed 0x01b4, .C_ADDI4SPN (c 5, 50), .ITYPE (200, r 2, r 13, .ADDI)⟩,
   ⟨138, .compressed 0x4711, .C_LI (4, r 14), .ITYPE (4, r 0, r 14, .ADDI)⟩,
   ⟨140, .base 0x0d000893, .ITYPE (208, r 0, r 17, .ADDI), .ITYPE (208, r 0, r 17, .ADDI)⟩,
   ⟨144, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨148, .base 0x00090513, .ITYPE (0, r 18, r 10, .ADDI), .ITYPE (0, r 18, r 10, .ADDI)⟩,
   ⟨152, .base 0x04010593, .ITYPE (64, r 2, r 11, .ADDI), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨156, .base 0x0c010613, .ITYPE (192, r 2, r 12, .ADDI), .ITYPE (192, r 2, r 12, .ADDI)⟩,
   ⟨160, .base 0x9e1ff0ef, .JAL (2095584, r 1), .JAL (2095584, r 1)⟩,
   ⟨164, .base 0x000b0513, .ITYPE (0, r 22, r 10, .ADDI), .ITYPE (0, r 22, r 10, .ADDI)⟩,
   ⟨168, .base 0x04010593, .ITYPE (64, r 2, r 11, .ADDI), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨172, .base 0x0c013603, .LOAD (192, r 2, r 12, false, 8), .LOAD (192, r 2, r 12, false, 8)⟩,
   ⟨176, .base 0x0c800893, .ITYPE (200, r 0, r 17, .ADDI), .ITYPE (200, r 0, r 17, .ADDI)⟩,
   ⟨180, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨184, .base 0x06054863, .BTYPE (112, r 0, r 10, .BLT), .BTYPE (112, r 0, r 10, .BLT)⟩,
   ⟨188, .base 0x000b0513, .ITYPE (0, r 22, r 10, .ADDI), .ITYPE (0, r 22, r 10, .ADDI)⟩,
   ⟨192, .base 0x40000593, .ITYPE (1024, r 0, r 11, .ADDI), .ITYPE (1024, r 0, r 11, .ADDI)⟩,
   ⟨196, .base 0x0c900893, .ITYPE (201, r 0, r 17, .ADDI), .ITYPE (201, r 0, r 17, .ADDI)⟩,
   ⟨200, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨204, .base 0x04054e63, .BTYPE (92, r 0, r 10, .BLT), .BTYPE (92, r 0, r 10, .BLT)⟩,
   ⟨208, .base 0x08000293, .ITYPE (128, r 0, r 5, .ADDI), .ITYPE (128, r 0, r 5, .ADDI)⟩,
   ⟨212, .base 0x0c513023, .STORE (192, r 5, r 2, 8), .STORE (192, r 5, r 2, 8)⟩,
   ⟨216, .base 0x000b0513, .ITYPE (0, r 22, r 10, .ADDI), .ITYPE (0, r 22, r 10, .ADDI)⟩,
   ⟨220, .base 0x04010593, .ITYPE (64, r 2, r 11, .ADDI), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨224, .base 0x0c010613, .ITYPE (192, r 2, r 12, .ADDI), .ITYPE (192, r 2, r 12, .ADDI)⟩,
   ⟨228, .base 0x0cc00893, .ITYPE (204, r 0, r 17, .ADDI), .ITYPE (204, r 0, r 17, .ADDI)⟩,
   ⟨232, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨236, .base 0x02054e63, .BTYPE (60, r 0, r 10, .BLT), .BTYPE (60, r 0, r 10, .BLT)⟩,
   ⟨240, .base 0x04010513, .ITYPE (64, r 2, r 10, .ADDI), .ITYPE (64, r 2, r 10, .ADDI)⟩,
   ⟨244, .base 0x0c010593, .ITYPE (192, r 2, r 11, .ADDI), .ITYPE (192, r 2, r 11, .ADDI)⟩,
   ⟨248, .base 0x00898613, .ITYPE (8, r 19, r 12, .ADDI), .ITYPE (8, r 19, r 12, .ADDI)⟩,
   ⟨252, .base 0x9f5ff0ef, .JAL (2095604, r 1), .JAL (2095604, r 1)⟩,
   ⟨256, .base 0x0204b283, .LOAD (32, r 9, r 5, false, 8), .LOAD (32, r 9, r 5, false, 8)⟩,
   ⟨260, .base 0x02848313, .ITYPE (40, r 9, r 6, .ADDI), .ITYPE (40, r 9, r 6, .ADDI)⟩,
   ⟨264, .base 0x00329393, .SHIFTIOP (3, r 5, r 7, .SLLI), .SHIFTIOP (3, r 5, r 7, .SLLI)⟩,
   ⟨268, .base 0x00730333, .RTYPE (r 7, r 6, r 6, .ADD), .RTYPE (r 7, r 6, r 6, .ADD)⟩,
   ⟨272, .base 0x01633023, .STORE (0, r 22, r 6, 8), .STORE (0, r 22, r 6, 8)⟩,
   ⟨276, .base 0x00128293, .ITYPE (1, r 5, r 5, .ADDI), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨280, .base 0x0254b023, .STORE (32, r 5, r 9, 8), .STORE (32, r 5, r 9, 8)⟩,
   ⟨284, .base 0x0200006f, .JAL (32, r 0), .JAL (32, r 0)⟩,
   ⟨288, .base 0x40a00ab3, .RTYPE (r 10, r 0, r 21, .SUB), .RTYPE (r 10, r 0, r 21, .SUB)⟩,
   ⟨292, .base 0x0140006f, .JAL (20, r 0), .JAL (20, r 0)⟩,
   ⟨296, .base 0x40a00ab3, .RTYPE (r 10, r 0, r 21, .SUB), .RTYPE (r 10, r 0, r 21, .SUB)⟩,
   ⟨300, .base 0x000b0513, .ITYPE (0, r 22, r 10, .ADDI), .ITYPE (0, r 22, r 10, .ADDI)⟩,
   ⟨304, .base 0x03900893, .ITYPE (57, r 0, r 17, .ADDI), .ITYPE (57, r 0, r 17, .ADDI)⟩,
   ⟨308, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨312, .base 0x0159b023, .STORE (0, r 21, r 19, 8), .STORE (0, r 21, r 19, 8)⟩,
   ⟨316, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨320, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨322, .compressed 0x64a2, .C_LDSP (1, r 9), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨324, .compressed 0x6942, .C_LDSP (2, r 18), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨326, .compressed 0x69e2, .C_LDSP (3, r 19), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨328, .compressed 0x7a02, .C_LDSP (4, r 20), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨330, .compressed 0x7aa2, .C_LDSP (5, r 21), .LOAD (40, r 2, r 21, false, 8)⟩,
   ⟨332, .compressed 0x7b42, .C_LDSP (6, r 22), .LOAD (48, r 2, r 22, false, 8)⟩,
   ⟨334, .base 0x0d010113, .ITYPE (208, r 2, r 2, .ADDI), .ITYPE (208, r 2, r 2, .ADDI)⟩,
   ⟨338, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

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

def executableExtent : Nat := 342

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

def siteAt (index : Fin 105) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 105) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 105) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 105) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 105) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellListen.RISCV64
