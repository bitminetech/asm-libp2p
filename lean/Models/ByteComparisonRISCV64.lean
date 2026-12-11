import Models.ByteComparisonImages
import Models.ByteEqualityRISCV64

noncomputable section

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions
open Libp2p.VarintLength.RISCV64 (encodingAt)
abbrev Encoding := Libp2p.VarintLength.RISCV64.Encoding
abbrev Site := Libp2p.VarintLength.RISCV64.Site
abbrev Index := Fin 24
abbrev Machine := Libp2p.VarintLength.RISCV64.Machine
def expand : instruction → Option ExecutionResult
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | instr => Libp2p.Copy.RISCV64.expand instr

def execute (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | some (.ExecuteAs scalar) => Libp2p.Copy.RISCV64.executeScalar scalar
  | _ => Libp2p.Copy.RISCV64.executeScalar instr

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .compressed 0x1141, .C_ADDI (-16, r 2), .ITYPE (-16, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe406, .C_SDSP (1, r 1), .STORE (8, r 1, r 2, 8)⟩,
   ⟨4, .base 0x02053283, .LOAD (32, r 10, r 5, false, 8), .LOAD (32, r 10, r 5, false, 8)⟩,
   ⟨8, .base 0x02853303, .LOAD (40, r 10, r 6, false, 8), .LOAD (40, r 10, r 6, false, 8)⟩,
   ⟨12, .base 0x02628c63, .BTYPE (56, r 6, r 5, .BEQ), .BTYPE (56, r 6, r 5, .BEQ)⟩,
   ⟨16, .base 0x00053383, .LOAD (0, r 10, r 7, false, 8), .LOAD (0, r 10, r 7, false, 8)⟩,
   ⟨20, .base 0x00853e03, .LOAD (8, r 10, r 28, false, 8), .LOAD (8, r 10, r 28, false, 8)⟩,
   ⟨24, .base 0x03c3e463, .BTYPE (40, r 28, r 7, .BLTU), .BTYPE (40, r 28, r 7, .BLTU)⟩,
   ⟨28, .base 0x41c383b3, .RTYPE (r 28, r 7, r 7, .SUB), .RTYPE (r 28, r 7, r 7, .SUB)⟩,
   ⟨32, .base 0x0253e063, .BTYPE (32, r 5, r 7, .BLTU), .BTYPE (32, r 5, r 7, .BLTU)⟩,
   ⟨36, .base 0x01053383, .LOAD (16, r 10, r 7, false, 8), .LOAD (16, r 10, r 7, false, 8)⟩,
   ⟨40, .base 0x01853e03, .LOAD (24, r 10, r 28, false, 8), .LOAD (24, r 10, r 28, false, 8)⟩,
   ⟨44, .base 0x01c3ea63, .BTYPE (20, r 28, r 7, .BLTU), .BTYPE (20, r 28, r 7, .BLTU)⟩,
   ⟨48, .base 0x41c383b3, .RTYPE (r 28, r 7, r 7, .SUB), .RTYPE (r 28, r 7, r 7, .SUB)⟩,
   ⟨52, .base 0x0063e663, .BTYPE (12, r 6, r 7, .BLTU), .BTYPE (12, r 6, r 7, .BLTU)⟩,
   ⟨56, .base 0x0006b023, .STORE (0, r 0, r 13, 8), .STORE (0, r 0, r 13, 8)⟩,
   ⟨60, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨62, .compressed 0xa029, .C_J 5, .JAL (10, r 0)⟩,
   ⟨64, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨66, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   ⟨68, .base 0xf4dff0ef, .JAL (-180, r 1), .JAL (-180, r 1)⟩,
   ⟨72, .compressed 0x60a2, .C_LDSP (1, r 1), .LOAD (8, r 2, r 1, false, 8)⟩,
   ⟨74, .compressed 0x0141, .C_ADDI (16, r 2), .ITYPE (16, r 2, r 2, .ADDI)⟩,
   ⟨76, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap fun site => site.encoding.bytes

theorem image_bytes : image = riscv64Bytes.map UInt8.toBitVec := by decide +kernel

theorem image_encodings :
    sites.map (fun site => encodingAt image site.offset) = sites.map (fun site => some site.encoding) := by
  decide +kernel

-- The 32-bit fetch of the last aligned compressed instruction reads two mapped pad bytes.
def executableExtent : Nat := 80

def siteAt (i : Fin 24) : Site := sites[i.val]
def sitePC (base : BitVec 64) (i : Fin 24) : BitVec 64 := base + BitVec.ofNat 64 (siteAt i).offset

def callee (base : BitVec 64) : BitVec 64 := base - 112#64

def sequentialTarget (base : BitVec 64) (i : Index) : BitVec 64 :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

structure Fetched (base : BitVec 64) (i : Index) (s t : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base i)
  fetched : (fetch ()).run s = .ok (Libp2p.VarintLength.RISCV64.Encoding.fetchResult (siteAt i).encoding) s
  decoded : (Libp2p.VarintLength.RISCV64.Encoding.decode (siteAt i).encoding).run s = .ok (siteAt i).instr s
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t

theorem call_target (base : BitVec 64) : sitePC base 20 + (-180#64) = callee base := by
  change base + 68#64 + (-180#64) = base - 112#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.ByteComparison.RISCV64
