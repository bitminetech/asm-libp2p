import Models.ConnRISCV64
import Models.QCloseRISCV64

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def conn (base : Address) : Address := base - 18496

def slot (base : Address) : Address := conn base - 80

instance connectionPlacement : Conn.RISCV64.Placement :=
  ⟨-80, by decide +kernel⟩

def sites : List Site :=
  [⟨0, .compressed 0x1101, .C_ADDI (-32, r 2), .ITYPE (-32, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xec06, .C_SDSP (3, r 1), .STORE (24, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe02a, .C_SDSP (0, r 10), .STORE (0, r 10, r 2, 8)⟩,
   ⟨6, .compressed 0xe42e, .C_SDSP (1, r 11), .STORE (8, r 11, r 2, 8)⟩,
   ⟨8, .compressed 0x05c1, .C_ADDI (16, r 11), .ITYPE (16, r 11, r 11, .ADDI)⟩,
   ⟨10, .compressed 0x0810, .C_ADDI4SPN (c 4, 4), .ITYPE (16, r 2, r 12, .ADDI)⟩,
   ⟨12, .base 0xfb4fb0ef, .JAL (-18508, r 1), .JAL (-18508, r 1)⟩,
   ⟨16, .compressed 0x63c2, .C_LDSP (2, r 7), .LOAD (16, r 2, r 7, false, 8)⟩,
   ⟨18, .base 0x02038263, .BTYPE (36, r 0, r 7, .BEQ), .BTYPE (36, r 0, r 7, .BEQ)⟩,
   ⟨22, .compressed 0x6502, .C_LDSP (0, r 10), .LOAD (0, r 2, r 10, false, 8)⟩,
   ⟨24, .compressed 0x65a2, .C_LDSP (1, r 11), .LOAD (8, r 2, r 11, false, 8)⟩,
   ⟨26, .compressed 0x93aa, .C_ADD (r 7, r 10), .RTYPE (r 10, r 7, r 7, .ADD)⟩,
   ⟨28, .base 0x0903b283, .LOAD (144, r 7, r 5, false, 8), .LOAD (144, r 7, r 5, false, 8)⟩,
   ⟨32, .base 0x0185b303, .LOAD (24, r 11, r 6, false, 8), .LOAD (24, r 11, r 6, false, 8)⟩,
   ⟨36, .base 0x00536363, .BTYPE (6, r 5, r 6, .BLTU), .BTYPE (6, r 5, r 6, .BLTU)⟩,
   ⟨40, .compressed 0x8316, .C_MV (r 6, r 5), .RTYPE (r 5, r 0, r 6, .ADD)⟩,
   ⟨42, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB), .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨46, .base 0x0853b823, .STORE (144, r 5, r 7, 8), .STORE (144, r 5, r 7, 8)⟩,
   ⟨50, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨52, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨54, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨56, .compressed 0x60e2, .C_LDSP (3, r 1), .LOAD (24, r 2, r 1, false, 8)⟩,
   ⟨58, .compressed 0x6105, .C_ADDI16SP 2, .ITYPE (32, r 2, r 2, .ADDI)⟩,
   ⟨60, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 64

def siteAt (i : Fin 24) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 24) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 24) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem call_edge (base : Address) : sitePC base 6 + (-18508#64) = conn base := by
  change base + 12#64 + (-18508#64) = base - 18496#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_J imm => some (execute_C_J imm)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | _ => QClose.RISCV64.expand i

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

def prepare (base : Address) (i : Fin 24) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : Address) (i : Fin 24) (s t : Machine) : Prop :=
  let row := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s = .ok (Encoding.fetchResult row.encoding) s ∧
    row.encoding.decode.run s = .ok row.instr s ∧
    (retireDecoded row.encoding.width row.instr).run s = .ok true t

end Libp2p.OnSent.RISCV64
