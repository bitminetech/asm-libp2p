import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact Linux RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .base 0x51053683, .LOAD (1296, r 10, r 13, false, 8), .LOAD (1296, r 10, r 13, false, 8)⟩,
   ⟨4, .base 0x51853703, .LOAD (1304, r 10, r 14, false, 8), .LOAD (1304, r 10, r 14, false, 8)⟩,
   ⟨8, .compressed 0x619c, .C_LD (0, c 3, c 7), .LOAD (0, r 11, r 15, false, 8)⟩,
   ⟨10, .base 0x0085b803, .LOAD (8, r 11, r 16, false, 8), .LOAD (8, r 11, r 16, false, 8)⟩,
   ⟨14, .compressed 0x4899, .C_LI (6, r 17), .ITYPE (6, r 0, r 17, .ADDI)⟩,
   ⟨16, .compressed 0xc315, .C_BEQZ (18, c 6), .BTYPE (36, r 0, r 14, .BEQ)⟩,
   ⟨18, .base 0x01068d63, .BTYPE (26, r 16, r 13, .BEQ), .BTYPE (26, r 16, r 13, .BEQ)⟩,
   ⟨22, .base 0x00d502b3, .RTYPE (r 13, r 10, r 5, .ADD), .RTYPE (r 13, r 10, r 5, .ADD)⟩,
   ⟨26, .base 0x0042e303, .LOAD (4, r 5, r 6, true, 4), .LOAD (4, r 5, r 6, true, 4)⟩,
   ⟨30, .base 0x01131763, .BTYPE (14, r 17, r 6, .BNE), .BTYPE (14, r 17, r 6, .BNE)⟩,
   ⟨34, .base 0x0102b303, .LOAD (16, r 5, r 6, false, 8), .LOAD (16, r 5, r 6, false, 8)⟩,
   ⟨38, .base 0x00f31363, .BTYPE (6, r 15, r 6, .BNE), .BTYPE (6, r 15, r 6, .BNE)⟩,
   ⟨42, .compressed 0xa031, .C_J 6, .JAL (12, r 0)⟩,
   ⟨44, .base 0x69068693, .ITYPE (1680, r 13, r 13, .ADDI), .ITYPE (1680, r 13, r 13, .ADDI)⟩,
   ⟨48, .compressed 0x177d, .C_ADDI (-1, r 14), .ITYPE (-1, r 14, r 14, .ADDI)⟩,
   ⟨50, .compressed 0xbff9, .C_J (-17), .JAL (-34, r 0)⟩,
   ⟨52, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨54, .compressed 0xe214, .C_SD (0, c 4, c 5), .STORE (0, r 13, r 12, 8)⟩,
   ⟨56, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨58, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_ADDI (offset, dest) => some (execute_C_ADDI offset dest)
  | .C_J offset => some (execute_C_J offset)
  | other => GsReady.RISCV64.expand other

abbrev executeScalar := Libp2p.ShellAddress.RISCV64.executeScalar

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

end Libp2p.PeerOther.RISCV64
