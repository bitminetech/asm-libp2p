import Models.WakeAtRISCV64
import Models.MplexHeaderRISCV64

noncomputable section

namespace Libp2p.KeepOutbound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def outboundBase (base : BitVec 64) : BitVec 64 := base - 1008

def sites : List Site :=
  [⟨0, .compressed 0x7119, .C_ADDI16SP (-8), .ITYPE ((-128), r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe422, .C_SDSP (1, r 8), .STORE (8, r 8, r 2, 8)⟩,
   ⟨6, .compressed 0xe826, .C_SDSP (2, r 9), .STORE (16, r 9, r 2, 8)⟩,
   ⟨8, .compressed 0xec4a, .C_SDSP (3, r 18), .STORE (24, r 18, r 2, 8)⟩,
   ⟨10, .compressed 0xf04e, .C_SDSP (4, r 19), .STORE (32, r 19, r 2, 8)⟩,
   ⟨12, .compressed 0xf452, .C_SDSP (5, r 20), .STORE (40, r 20, r 2, 8)⟩,
   ⟨14, .compressed 0xf856, .C_SDSP (6, r 21), .STORE (48, r 21, r 2, 8)⟩,
   ⟨16, .compressed 0xfc5a, .C_SDSP (7, r 22), .STORE (56, r 22, r 2, 8)⟩,
   ⟨18, .compressed 0xe0de, .C_SDSP (8, r 23), .STORE (64, r 23, r 2, 8)⟩,
   ⟨20, .compressed 0xe4e2, .C_SDSP (9, r 24), .STORE (72, r 24, r 2, 8)⟩,
   ⟨22, .compressed 0xe8e6, .C_SDSP (10, r 25), .STORE (80, r 25, r 2, 8)⟩,
   ⟨24, .compressed 0xecea, .C_SDSP (11, r 26), .STORE (88, r 26, r 2, 8)⟩,
   ⟨26, .compressed 0xf0ee, .C_SDSP (12, r 27), .STORE (96, r 27, r 2, 8)⟩,
   ⟨28, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨30, .compressed 0x8c32, .C_MV (r 24, r 12), .RTYPE (r 12, r 0, r 24, .ADD)⟩,
   ⟨32, .base 0x0005b903, .LOAD (0, r 11, r 18, false, 8), .LOAD (0, r 11, r 18, false, 8)⟩,
   ⟨36, .base 0x0085b983, .LOAD (8, r 11, r 19, false, 8), .LOAD (8, r 11, r 19, false, 8)⟩,
   ⟨40, .base 0x0105bb83, .LOAD (16, r 11, r 23, false, 8), .LOAD (16, r 11, r 23, false, 8)⟩,
   ⟨44, .base 0x01396363, .BTYPE (6, r 19, r 18, .BLTU), .BTYPE (6, r 19, r 18, .BLTU)⟩,
   ⟨48, .compressed 0x894e, .C_MV (r 18, r 19), .RTYPE (r 19, r 0, r 18, .ADD)⟩,
   ⟨50, .compressed 0x4a01, .C_LI (0, r 20), .ITYPE (0, r 0, r 20, .ADDI)⟩,
   ⟨52, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨54, .base 0x012afd63, .BTYPE (26, r 18, r 21, .BGEU), .BTYPE (26, r 18, r 21, .BGEU)⟩,
   ⟨58, .compressed 0xf8d6, .C_SDSP (14, r 21), .STORE (112, r 21, r 2, 8)⟩,
   ⟨60, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨62, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨64, .compressed 0x8662, .C_MV (r 12, r 24), .RTYPE (r 24, r 0, r 12, .ADD)⟩,
   ⟨66, .compressed 0x18b4, .C_ADDI4SPN (c 5, 30), .ITYPE (120, r 2, r 13, .ADDI)⟩,
   ⟨68, .base 0xbcdff0ef, .JAL (2096076, r 1), .JAL (2096076, r 1)⟩,
   ⟨72, .compressed 0x7566, .C_LDSP (15, r 10), .LOAD (120, r 2, r 10, false, 8)⟩,
   ⟨74, .compressed 0x9a2a, .C_ADD (r 20, r 10), .RTYPE (r 10, r 20, r 20, .ADD)⟩,
   ⟨76, .compressed 0x0a85, .C_ADDI (1, r 21), .ITYPE (1, r 21, r 21, .ADDI)⟩,
   ⟨78, .compressed 0xb7e5, .C_J 2036, .JAL (2097128, r 0)⟩,
   ⟨80, .compressed 0x8aca, .C_MV (r 21, r 18), .RTYPE (r 18, r 0, r 21, .ADD)⟩,
   ⟨82, .compressed 0x8b4a, .C_MV (r 22, r 18), .RTYPE (r 18, r 0, r 22, .ADD)⟩,
   ⟨84, .base 0x057a7a63, .BTYPE (84, r 23, r 20, .BGEU), .BTYPE (84, r 23, r 20, .BGEU)⟩,
   ⟨88, .base 0x053af863, .BTYPE (80, r 19, r 21, .BGEU), .BTYPE (80, r 19, r 21, .BGEU)⟩,
   ⟨92, .compressed 0xf8d6, .C_SDSP (14, r 21), .STORE (112, r 21, r 2, 8)⟩,
   ⟨94, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨96, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨98, .compressed 0x8662, .C_MV (r 12, r 24), .RTYPE (r 24, r 0, r 12, .ADD)⟩,
   ⟨100, .compressed 0x18b4, .C_ADDI4SPN (c 5, 30), .ITYPE (120, r 2, r 13, .ADDI)⟩,
   ⟨102, .base 0xbabff0ef, .JAL (2096042, r 1), .JAL (2096042, r 1)⟩,
   ⟨106, .compressed 0x7566, .C_LDSP (15, r 10), .LOAD (120, r 2, r 10, false, 8)⟩,
   ⟨108, .compressed 0xcd05, .C_BEQZ (28, c 2), .BTYPE (56, r 0, r 10, .BEQ)⟩,
   ⟨110, .base 0x020b0d63, .BTYPE (58, r 0, r 22, .BEQ), .BTYPE (58, r 0, r 22, .BEQ)⟩,
   ⟨114, .compressed 0x1b7d, .C_ADDI ((-1), r 22), .ITYPE ((-1), r 22, r 22, .ADDI)⟩,
   ⟨116, .compressed 0xf8da, .C_SDSP (14, r 22), .STORE (112, r 22, r 2, 8)⟩,
   ⟨118, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨120, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨122, .compressed 0x8662, .C_MV (r 12, r 24), .RTYPE (r 24, r 0, r 12, .ADD)⟩,
   ⟨124, .compressed 0x18b4, .C_ADDI4SPN (c 5, 30), .ITYPE (120, r 2, r 13, .ADDI)⟩,
   ⟨126, .base 0xb93ff0ef, .JAL (2096018, r 1), .JAL (2096018, r 1)⟩,
   ⟨130, .compressed 0x7566, .C_LDSP (15, r 10), .LOAD (120, r 2, r 10, false, 8)⟩,
   ⟨132, .compressed 0xf56d, .C_BNEZ (245, c 2), .BTYPE (8170, r 0, r 10, .BNE)⟩,
   ⟨134, .base 0x002a9293, .SHIFTIOP (2, r 21, r 5, .SLLI), .SHIFTIOP (2, r 21, r 5, .SLLI)⟩,
   ⟨138, .compressed 0x92a6, .C_ADD (r 5, r 9), .RTYPE (r 9, r 5, r 5, .ADD)⟩,
   ⟨140, .base 0x002b1313, .SHIFTIOP (2, r 22, r 6, .SLLI), .SHIFTIOP (2, r 22, r 6, .SLLI)⟩,
   ⟨144, .compressed 0x9326, .C_ADD (r 6, r 9), .RTYPE (r 9, r 6, r 6, .ADD)⟩,
   ⟨146, .base 0x0002e383, .LOAD (0, r 5, r 7, true, 4), .LOAD (0, r 5, r 7, true, 4)⟩,
   ⟨150, .base 0x00036e03, .LOAD (0, r 6, r 28, true, 4), .LOAD (0, r 6, r 28, true, 4)⟩,
   ⟨154, .base 0x00732023, .STORE (0, r 7, r 6, 4), .STORE (0, r 7, r 6, 4)⟩,
   ⟨158, .base 0x01c2a023, .STORE (0, r 28, r 5, 4), .STORE (0, r 28, r 5, 4)⟩,
   ⟨162, .compressed 0x0a05, .C_ADDI (1, r 20), .ITYPE (1, r 20, r 20, .ADDI)⟩,
   ⟨164, .compressed 0x0a85, .C_ADDI (1, r 21), .ITYPE (1, r 21, r 21, .ADDI)⟩,
   ⟨166, .compressed 0xb77d, .C_J 2007, .JAL (2097070, r 0)⟩,
   ⟨168, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨170, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨172, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨174, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨176, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨178, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨180, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨182, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨184, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨186, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨188, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨190, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨192, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨194, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩,
   ⟨196, .compressed 0x6109, .C_ADDI16SP 8, .ITYPE (128, r 2, r 2, .ADDI)⟩,
   ⟨198, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | i => (MplexHeader.RISCV64.expand i).orElse fun _ => ShellSize.RISCV64.expand i

abbrev executeScalar := ShellSize.RISCV64.executeScalar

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

open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def executableExtent : Nat := 202

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def fetchedEncoding : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def siteAt (i : Fin 83) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 83) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 83) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 83) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : BitVec 64) (i : Fin 83) (s t : Machine) : Prop :=
  let sit := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (fetchedEncoding sit.encoding) s ∧
    sit.encoding.decode.run s = .ok sit.instr s ∧
    (retireDecoded sit.encoding.width sit.instr).run s = .ok true t


end Libp2p.KeepOutbound.RISCV64
