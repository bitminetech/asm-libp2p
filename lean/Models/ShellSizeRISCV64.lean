import Models.YamuxHeaderRISCV64
import Models.VarintLengthRISCV64

noncomputable section

namespace Libp2p.ShellSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private def multiply (right left dst : BitVec 5) : instruction :=
  .MUL (r right, r left, r dst,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

/-- The Linux linked image includes the final displacements of all four branches. -/
def sites : List Site :=
  [⟨0, .compressed 0x6110, .C_LD (0, c 2, c 4), .LOAD (0, r 10, r 12, false, 8)⟩,
   ⟨2, .compressed 0x6514, .C_LD (1, c 2, c 5), .LOAD (8, r 10, r 13, false, 8)⟩,
   ⟨4, .compressed 0xce15, .C_BEQZ (30, c 4), .BTYPE (60, r 0, r 12, .BEQ)⟩,
   ⟨6, .compressed 0x62c1, .C_LUI (16, r 5), .UTYPE (16, r 5, .LUI)⟩,
   ⟨8, .base 0x02c2ec63, .BTYPE (56, r 12, r 5, .BLTU), .BTYPE (56, r 12, r 5, .BLTU)⟩,
   ⟨12, .compressed 0x6285, .C_LUI (1, r 5), .UTYPE (1, r 5, .LUI)⟩,
   ⟨14, .base 0x0256e963, .BTYPE (50, r 5, r 13, .BLTU), .BTYPE (50, r 5, r 13, .BLTU)⟩,
   ⟨18, .base 0x400002b7, .UTYPE (262144, r 5, .LUI), .UTYPE (262144, r 5, .LUI)⟩,
   ⟨22, .base 0x02d2e563, .BTYPE (42, r 13, r 5, .BLTU), .BTYPE (42, r 13, r 5, .BLTU)⟩,
   ⟨26, .compressed 0x069d, .C_ADDI (7, r 13), .ITYPE (7, r 13, r 13, .ADDI)⟩,
   ⟨28, .compressed 0x9ae1, .C_ANDI (56, c 5), .ITYPE (4088, r 13, r 13, .ANDI)⟩,
   ⟨30, .base 0x02068713, .ITYPE (32, r 13, r 14, .ADDI), .ITYPE (32, r 13, r 14, .ADDI)⟩,
   ⟨34, .base 0x10800793, .ITYPE (264, r 0, r 15, .ADDI), .ITYPE (264, r 0, r 15, .ADDI)⟩,
   ⟨38, .base 0x01860813, .ITYPE (24, r 12, r 16, .ADDI), .ITYPE (24, r 12, r 16, .ADDI)⟩,
   ⟨42, .compressed 0x42c1, .C_LI (16, r 5), .ITYPE (16, r 0, r 5, .ADDI)⟩,
   ⟨44, .base 0x02580833, multiply 5 16 16, multiply 5 16 16⟩,
   ⟨48, .compressed 0x983e, .C_ADD (r 16, r 15), .RTYPE (r 15, r 16, r 16, .ADD)⟩,
   ⟨50, .base 0x02e608b3, multiply 14 12 17, multiply 14 12 17⟩,
   ⟨54, .compressed 0x98c2, .C_ADD (r 17, r 16), .RTYPE (r 16, r 17, r 17, .ADD)⟩,
   ⟨56, .base 0x0115b023, .STORE (0, r 17, r 11, 8), .STORE (0, r 17, r 11, 8)⟩,
   ⟨60, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨62, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨64, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨66, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_ANDI (imm, dst) => some (execute_C_ANDI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

def executeScalar : instruction → SailM ExecutionResult
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .RTYPE (rs2, rs1, dst, op) => execute_RTYPE rs2 rs1 dst op
  | .MUL (rs2, rs1, dst, op) => execute_MUL rs2 rs1 dst op
  | other => Libp2p.VarintLength.RISCV64.executeScalar other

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

def siteAt (index : Fin sites.length) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin sites.length) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin sites.length) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin sites.length) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin sites.length) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellSize.RISCV64
