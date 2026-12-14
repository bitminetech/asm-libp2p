import Models.QEventRISCV64
import Models.StreamHandleRISCV64
import Models.PeerFind

noncomputable section

namespace Libp2p.PeerFind.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def compareAt (base : Address) : Address := base - 22064

def resume (base : Address) : Address := base + 104

def sites : List Site :=
  [⟨0, .compressed 0x7171, .C_ADDI16SP (-11), .ITYPE (-176, r 2, r 2, .ADDI)⟩,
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
   ⟨28, .compressed 0x8b2a, .C_MV (r 22, r 10), .RTYPE (r 10, r 0, r 22, .ADD)⟩,
   ⟨30, .compressed 0x84ae, .C_MV (r 9, r 11), .RTYPE (r 11, r 0, r 9, .ADD)⟩,
   ⟨32, .base 0x00063903, .LOAD (0, r 12, r 18, false, 8), .LOAD (0, r 12, r 18, false, 8)⟩,
   ⟨36, .compressed 0x8ab6, .C_MV (r 21, r 13), .RTYPE (r 13, r 0, r 21, .ADD)⟩,
   ⟨38, .base 0x530b3983, .LOAD (1328, r 22, r 19, false, 8), .LOAD (1328, r 22, r 19, false, 8)⟩,
   ⟨42, .compressed 0x99da, .C_ADD (r 19, r 22), .RTYPE (r 22, r 19, r 19, .ADD)⟩,
   ⟨44, .base 0x538b3a03, .LOAD (1336, r 22, r 20, false, 8), .LOAD (1336, r 22, r 20, false, 8)⟩,
   ⟨48, .base 0x040a0563, .BTYPE (74, r 0, r 20, .BEQ), .BTYPE (74, r 0, r 20, .BEQ)⟩,
   ⟨52, .base 0x0049e283, .LOAD (4, r 19, r 5, true, 4), .LOAD (4, r 19, r 5, true, 4)⟩,
   ⟨56, .base 0x02028d63, .BTYPE (58, r 0, r 5, .BEQ), .BTYPE (58, r 0, r 5, .BEQ)⟩,
   ⟨60, .base 0x01898513, .ITYPE (24, r 19, r 10, .ADDI), .ITYPE (24, r 19, r 10, .ADDI)⟩,
   ⟨64, .base 0x0109b583, .LOAD (16, r 19, r 11, false, 8), .LOAD (16, r 19, r 11, false, 8)⟩,
   ⟨68, .compressed 0x8626, .C_MV (r 12, r 9), .RTYPE (r 9, r 0, r 12, .ADD)⟩,
   ⟨70, .compressed 0x86ca, .C_MV (r 13, r 18), .RTYPE (r 18, r 0, r 13, .ADD)⟩,
   ⟨72, .base 0x03000293, .ITYPE (48, r 0, r 5, .ADDI), .ITYPE (48, r 0, r 5, .ADDI)⟩,
   ⟨76, .compressed 0xe116, .C_SDSP (16, r 5), .STORE (128, r 5, r 2, 8)⟩,
   ⟨78, .base 0x03000293, .ITYPE (48, r 0, r 5, .ADDI), .ITYPE (48, r 0, r 5, .ADDI)⟩,
   ⟨82, .compressed 0xf896, .C_SDSP (14, r 5), .STORE (112, r 5, r 2, 8)⟩,
   ⟨84, .compressed 0xfc82, .C_SDSP (15, r 0), .STORE (120, r 0, r 2, 8)⟩,
   ⟨86, .compressed 0xe502, .C_SDSP (17, r 0), .STORE (136, r 0, r 2, 8)⟩,
   ⟨88, .compressed 0xe92e, .C_SDSP (18, r 11), .STORE (144, r 11, r 2, 8)⟩,
   ⟨90, .compressed 0xed36, .C_SDSP (19, r 13), .STORE (152, r 13, r 2, 8)⟩,
   ⟨92, .compressed 0xf102, .C_SDSP (20, r 0), .STORE (160, r 0, r 2, 8)⟩,
   ⟨94, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨96, .compressed 0x1888, .C_ADDI4SPN (c 2, 28), .ITYPE (112, r 2, r 10, .ADDI)⟩,
   ⟨98, .compressed 0x1114, .C_ADDI4SPN (c 5, 40), .ITYPE (160, r 2, r 13, .ADDI)⟩,
   ⟨100, .base 0x96dfa0ef, .JAL (-22164, r 1), .JAL (-22164, r 1)⟩,
   ⟨104, .compressed 0x750a, .C_LDSP (20, r 10), .LOAD (160, r 2, r 10, false, 8)⟩,
   ⟨106, .compressed 0xc501, .C_BEQZ (4, c 2), .BTYPE (8, r 0, r 10, .BEQ)⟩,
   ⟨108, .base 0x41698533, .RTYPE (r 22, r 19, r 10, .SUB), .RTYPE (r 22, r 19, r 10, .SUB)⟩,
   ⟨112, .compressed 0xa031, .C_J 6, .JAL (12, r 0)⟩,
   ⟨114, .base 0x0b898993, .ITYPE (184, r 19, r 19, .ADDI), .ITYPE (184, r 19, r 19, .ADDI)⟩,
   ⟨118, .compressed 0x1a7d, .C_ADDI (-1, r 20), .ITYPE (-1, r 20, r 20, .ADDI)⟩,
   ⟨120, .compressed 0xbf65, .C_J (-36), .JAL (-72, r 0)⟩,
   ⟨122, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨124, .base 0x00aab023, .STORE (0, r 10, r 21, 8), .STORE (0, r 10, r 21, 8)⟩,
   ⟨128, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨130, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨132, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨134, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨136, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨138, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨140, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨142, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨144, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨146, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨148, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨150, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨152, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨154, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩,
   ⟨156, .compressed 0x614d, .C_ADDI16SP 11, .ITYPE (176, r 2, r 2, .ADDI)⟩,
   ⟨158, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 162

def siteAt (i : Fin 66) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 66) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 66) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

set_option maxRecDepth 3000 in
theorem call_target (base : Address) : sitePC base ⟨40, by decide⟩ + (-22164#64) = compareAt base := by
  change base + 100#64 + (-22164#64) = base - 22064#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | _ => StreamHandle.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => QEvent.RISCV64.executeScalar scalar
  | _ => QEvent.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def prepare (base : Address) (i : Fin 66) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : Address) (i : Fin 66) (s t : Machine) : Prop :=
  let row := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s = .ok (Handle.RISCV64.Encoding.fetchResult row.encoding) s ∧
    row.encoding.decode.run s = .ok row.instr s ∧
    (retireDecoded row.encoding.width row.instr).run s = .ok true t

end Libp2p.PeerFind.RISCV64
