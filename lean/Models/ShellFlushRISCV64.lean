import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf6010113, .ITYPE (3936, r 2, r 2, .ADDI), .ITYPE (3936, r 2, r 2, .ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0, r 1, r 2, 8), .STORE (0, r 1, r 2, 8)⟩,
   ⟨8, .base 0x00913423, .STORE (8, r 9, r 2, 8), .STORE (8, r 9, r 2, 8)⟩,
   ⟨12, .base 0x01213823, .STORE (16, r 18, r 2, 8), .STORE (16, r 18, r 2, 8)⟩,
   ⟨16, .base 0x01313c23, .STORE (24, r 19, r 2, 8), .STORE (24, r 19, r 2, 8)⟩,
   ⟨20, .base 0x03413023, .STORE (32, r 20, r 2, 8), .STORE (32, r 20, r 2, 8)⟩,
   ⟨24, .base 0x03513423, .STORE (40, r 21, r 2, 8), .STORE (40, r 21, r 2, 8)⟩,
   ⟨28, .base 0x00050493, .ITYPE (0, r 10, r 9, .ADDI), .ITYPE (0, r 10, r 9, .ADDI)⟩,
   ⟨32, .base 0x00058913, .ITYPE (0, r 11, r 18, .ADDI), .ITYPE (0, r 11, r 18, .ADDI)⟩,
   ⟨36, .base 0x0184ba03, .LOAD (24, r 9, r 20, false, 8), .LOAD (24, r 9, r 20, false, 8)⟩,
   ⟨40, .base 0x0e0a0863, .BTYPE (240, r 0, r 20, .BEQ), .BTYPE (240, r 0, r 20, .BEQ)⟩,
   ⟨44, .base 0x00093283, .LOAD (0, r 18, r 5, false, 8), .LOAD (0, r 18, r 5, false, 8)⟩,
   ⟨48, .base 0x00893303, .LOAD (8, r 18, r 6, false, 8), .LOAD (8, r 18, r 6, false, 8)⟩,
   ⟨52, .base 0x01093383, .LOAD (16, r 18, r 7, false, 8), .LOAD (16, r 18, r 7, false, 8)⟩,
   ⟨56, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB), .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨60, .base 0x407282b3, .RTYPE (r 7, r 5, r 5, .SUB), .RTYPE (r 7, r 5, r 5, .SUB)⟩,
   ⟨64, .base 0x00100513, .ITYPE (1, r 0, r 10, .ADDI), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨68, .base 0x04000313, .ITYPE (64, r 0, r 6, .ADDI), .ITYPE (64, r 0, r 6, .ADDI)⟩,
   ⟨72, .base 0x0c62ea63, .BTYPE (212, r 6, r 5, .BLTU), .BTYPE (212, r 6, r 5, .BLTU)⟩,
   ⟨76, .base 0x00000993, .ITYPE (0, r 0, r 19, .ADDI), .ITYPE (0, r 0, r 19, .ADDI)⟩,
   ⟨80, .base 0x00000a93, .ITYPE (0, r 0, r 21, .ADDI), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨84, .base 0x0004b503, .LOAD (0, r 9, r 10, false, 8), .LOAD (0, r 9, r 10, false, 8)⟩,
   ⟨88, .base 0x02048593, .ITYPE (32, r 9, r 11, .ADDI), .ITYPE (32, r 9, r 11, .ADDI)⟩,
   ⟨92, .base 0x013585b3, .RTYPE (r 19, r 11, r 11, .ADD), .RTYPE (r 19, r 11, r 11, .ADD)⟩,
   ⟨96, .base 0x413a0633, .RTYPE (r 19, r 20, r 12, .SUB), .RTYPE (r 19, r 20, r 12, .SUB)⟩,
   ⟨100, .base 0x000046b7, .UTYPE (4, r 13, .LUI), .UTYPE (4, r 13, .LUI)⟩,
   ⟨104, .base 0x04068693, .ITYPE (64, r 13, r 13, .ADDI), .ITYPE (64, r 13, r 13, .ADDI)⟩,
   ⟨108, .base 0x00000713, .ITYPE (0, r 0, r 14, .ADDI), .ITYPE (0, r 0, r 14, .ADDI)⟩,
   ⟨112, .base 0x00000793, .ITYPE (0, r 0, r 15, .ADDI), .ITYPE (0, r 0, r 15, .ADDI)⟩,
   ⟨116, .base 0x0ce00893, .ITYPE (206, r 0, r 17, .ADDI), .ITYPE (206, r 0, r 17, .ADDI)⟩,
   ⟨120, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨124, .base 0xff500f93, .ITYPE (4085, r 0, r 31, .ADDI), .ITYPE (4085, r 0, r 31, .ADDI)⟩,
   ⟨128, .base 0x01f50a63, .BTYPE (20, r 31, r 10, .BEQ), .BTYPE (20, r 31, r 10, .BEQ)⟩,
   ⟨132, .base 0x00050863, .BTYPE (16, r 0, r 10, .BEQ), .BTYPE (16, r 0, r 10, .BEQ)⟩,
   ⟨136, .base 0x06aa6863, .BTYPE (112, r 10, r 20, .BLTU), .BTYPE (112, r 10, r 20, .BLTU)⟩,
   ⟨140, .base 0x00a989b3, .RTYPE (r 10, r 19, r 19, .ADD), .RTYPE (r 10, r 19, r 19, .ADD)⟩,
   ⟨144, .base 0xfd4992e3, .BTYPE (8132, r 20, r 19, .BNE), .BTYPE (8132, r 20, r 19, .BNE)⟩,
   ⟨148, .base 0x08098263, .BTYPE (132, r 0, r 19, .BEQ), .BTYPE (132, r 0, r 19, .BEQ)⟩,
   ⟨152, .base 0x07010513, .ITYPE (112, r 2, r 10, .ADDI), .ITYPE (112, r 2, r 10, .ADDI)⟩,
   ⟨156, .base 0x00100293, .ITYPE (1, r 0, r 5, .ADDI), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨160, .base 0x00553023, .STORE (0, r 5, r 10, 8), .STORE (0, r 5, r 10, 8)⟩,
   ⟨164, .base 0x00053423, .STORE (8, r 0, r 10, 8), .STORE (8, r 0, r 10, 8)⟩,
   ⟨168, .base 0x01453823, .STORE (16, r 20, r 10, 8), .STORE (16, r 20, r 10, 8)⟩,
   ⟨172, .base 0x01353c23, .STORE (24, r 19, r 10, 8), .STORE (24, r 19, r 10, 8)⟩,
   ⟨176, .base 0x02053023, .STORE (32, r 0, r 10, 8), .STORE (32, r 0, r 10, 8)⟩,
   ⟨180, .base 0x413a0a33, .RTYPE (r 19, r 20, r 20, .SUB), .RTYPE (r 19, r 20, r 20, .SUB)⟩,
   ⟨184, .base 0x03453423, .STORE (40, r 20, r 10, 8), .STORE (40, r 20, r 10, 8)⟩,
   ⟨188, .base 0x00050593, .ITYPE (0, r 10, r 11, .ADDI), .ITYPE (0, r 10, r 11, .ADDI)⟩,
   ⟨192, .base 0x02048613, .ITYPE (32, r 9, r 12, .ADDI), .ITYPE (32, r 9, r 12, .ADDI)⟩,
   ⟨196, .base 0x07c000ef, .JAL (124, r 1), .JAL (124, r 1)⟩,
   ⟨200, .base 0x0144bc23, .STORE (24, r 20, r 9, 8), .STORE (24, r 20, r 9, 8)⟩,
   ⟨204, .base 0x00090513, .ITYPE (0, r 18, r 10, .ADDI), .ITYPE (0, r 18, r 10, .ADDI)⟩,
   ⟨208, .base 0x00500593, .ITYPE (5, r 0, r 11, .ADDI), .ITYPE (5, r 0, r 11, .ADDI)⟩,
   ⟨212, .base 0x0084b603, .LOAD (8, r 9, r 12, false, 8), .LOAD (8, r 9, r 12, false, 8)⟩,
   ⟨216, .base 0x00098693, .ITYPE (0, r 19, r 13, .ADDI), .ITYPE (0, r 19, r 13, .ADDI)⟩,
   ⟨220, .base 0x06b13823, .STORE (112, r 11, r 2, 8), .STORE (112, r 11, r 2, 8)⟩,
   ⟨224, .base 0x06c13c23, .STORE (120, r 12, r 2, 8), .STORE (120, r 12, r 2, 8)⟩,
   ⟨228, .base 0x08d13023, .STORE (128, r 13, r 2, 8), .STORE (128, r 13, r 2, 8)⟩,
   ⟨232, .base 0x07010593, .ITYPE (112, r 2, r 11, .ADDI), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨236, .base 0xe55ff0ef, .JAL (2096724, r 1), .JAL (2096724, r 1)⟩,
   ⟨240, .base 0x020a8463, .BTYPE (40, r 0, r 21, .BEQ), .BTYPE (40, r 0, r 21, .BEQ)⟩,
   ⟨244, .base 0x00c0006f, .JAL (12, r 0), .JAL (12, r 0)⟩,
   ⟨248, .base 0x40a00ab3, .RTYPE (r 10, r 0, r 21, .SUB), .RTYPE (r 10, r 0, r 21, .SUB)⟩,
   ⟨252, .base 0xfc0998e3, .BTYPE (8144, r 0, r 19, .BNE), .BTYPE (8144, r 0, r 19, .BNE)⟩,
   ⟨256, .base 0x00048513, .ITYPE (0, r 9, r 10, .ADDI), .ITYPE (0, r 9, r 10, .ADDI)⟩,
   ⟨260, .base 0x00090593, .ITYPE (0, r 18, r 11, .ADDI), .ITYPE (0, r 18, r 11, .ADDI)⟩,
   ⟨264, .base 0x000a8613, .ITYPE (0, r 21, r 12, .ADDI), .ITYPE (0, r 21, r 12, .ADDI)⟩,
   ⟨268, .base 0x06c13823, .STORE (112, r 12, r 2, 8), .STORE (112, r 12, r 2, 8)⟩,
   ⟨272, .base 0x07010613, .ITYPE (112, r 2, r 12, .ADDI), .ITYPE (112, r 2, r 12, .ADDI)⟩,
   ⟨276, .base 0xe6dff0ef, .JAL (2096748, r 1), .JAL (2096748, r 1)⟩,
   ⟨280, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨284, .base 0x00013083, .LOAD (0, r 2, r 1, false, 8), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨288, .base 0x00813483, .LOAD (8, r 2, r 9, false, 8), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨292, .base 0x01013903, .LOAD (16, r 2, r 18, false, 8), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨296, .base 0x01813983, .LOAD (24, r 2, r 19, false, 8), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨300, .base 0x02013a03, .LOAD (32, r 2, r 20, false, 8), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨304, .base 0x02813a83, .LOAD (40, r 2, r 21, false, 8), .LOAD (40, r 2, r 21, false, 8)⟩,
   ⟨308, .base 0x0a010113, .ITYPE (160, r 2, r 2, .ADDI), .ITYPE (160, r 2, r 2, .ADDI)⟩,
   ⟨312, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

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

def executableExtent : Nat := 316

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
  | .Regidx 9 => s.regs.get? .x9
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 18 => s.regs.get? .x18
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

def siteAt (index : Fin 79) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 79) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 79) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 79) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 79) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellFlush.RISCV64
