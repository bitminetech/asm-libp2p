import Models.QEventRISCV64

noncomputable section

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
abbrev Site := QEvent.RISCV64.Site

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x6190, .C_LD (0, c 3, c 4), .LOAD (0, r 11, r 12, false, 8)⟩,
   ⟨2, .compressed 0x658c, .C_LD (1, c 3, c 3), .LOAD (8, r 11, r 11, false, 8)⟩,
   ⟨4, .compressed 0x962a, .C_ADD (r 12, r 10), .RTYPE (r 10, r 12, r 12, .ADD)⟩,
   ⟨6, .base 0x00b507b3, .RTYPE (r 11, r 10, r 15, .ADD), .RTYPE (r 11, r 10, r 15, .ADD)⟩,
   ⟨10, .compressed 0x7234, .C_LD (12, c 4, c 5), .LOAD (96, r 12, r 13, false, 8)⟩,
   ⟨12, .base 0x06863803, .LOAD (104, r 12, r 16, false, 8), .LOAD (104, r 12, r 16, false, 8)⟩,
   ⟨16, .compressed 0x679c, .C_LD (1, c 7, c 7), .LOAD (8, r 15, r 15, false, 8)⟩,
   ⟨18, .compressed 0x577d, .C_LI (-1, r 14), .ITYPE (-1, r 0, r 14, .ADDI)⟩,
   ⟨20, .base 0x00e69463, .BTYPE (8, r 14, r 13, .BNE), .BTYPE (8, r 14, r 13, .BNE)⟩,
   ⟨24, .compressed 0xee2c, .C_SD (11, c 4, c 3), .STORE (88, r 11, r 12, 8)⟩,
   ⟨26, .compressed 0xa019, .C_J (3), .JAL (6, r 0)⟩,
   ⟨28, .compressed 0x96aa, .C_ADD (r 13, r 10), .RTYPE (r 10, r 13, r 13, .ADD)⟩,
   ⟨30, .compressed 0xe28c, .C_SD (0, c 5, c 3), .STORE (0, r 11, r 13, 8)⟩,
   ⟨32, .compressed 0xf22c, .C_SD (12, c 4, c 3), .STORE (96, r 11, r 12, 8)⟩,
   ⟨34, .compressed 0x983e, .C_ADD (r 16, r 15), .RTYPE (r 15, r 16, r 16, .ADD)⟩,
   ⟨36, .base 0x07063423, .STORE (104, r 16, r 12, 8), .STORE (104, r 16, r 12, 8)⟩,
   ⟨40, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨42, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)
def executableExtent : Nat := 46
def siteAt (index : Fin 18) : Site := sites[index.val]

abbrev Machine := QEvent.RISCV64.Machine
abbrev Encoding := QEvent.RISCV64.Encoding
abbrev executeScalar := QEvent.RISCV64.executeScalar
abbrev put := Discv5.RISCV64.LinuxRAM.put

def expand : instruction → Option ExecutionResult
  | .C_J immediate => some (execute_C_J immediate)
  | i => QEvent.RISCV64.expand i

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

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

end Libp2p.StreamAppend.RISCV64
