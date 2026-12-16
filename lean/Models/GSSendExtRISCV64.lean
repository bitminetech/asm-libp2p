import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GSSendExt

noncomputable section

namespace Libp2p.GSSendExt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfe010113, .ITYPE (-32,r 2,r 2,.ADDI), .ITYPE (-32,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨16, .base 0x4c053603, .LOAD (1216,r 10,r 12,false,8), .LOAD (1216,r 10,r 12,false,8)⟩,
   ⟨20, .base 0x04060c63, .BTYPE (88,r 0,r 12,.BEQ), .BTYPE (88,r 0,r 12,.BEQ)⟩,
   ⟨24, .base 0x00400613, .ITYPE (4,r 0,r 12,.ADDI), .ITYPE (4,r 0,r 12,.ADDI)⟩,
   ⟨28, .base 0x00c5b823, .STORE (16,r 12,r 11,8), .STORE (16,r 12,r 11,8)⟩,
   ⟨32, .base 0x00300613, .ITYPE (3,r 0,r 12,.ADDI), .ITYPE (3,r 0,r 12,.ADDI)⟩,
   ⟨36, .base 0x00c5bc23, .STORE (24,r 12,r 11,8), .STORE (24,r 12,r 11,8)⟩,
   ⟨40, .base 0x588010ef, .JAL (5512,r 1), .JAL (5512,r 1)⟩,
   ⟨44, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨48, .base 0x0085b603, .LOAD (8,r 11,r 12,false,8), .LOAD (8,r 11,r 12,false,8)⟩,
   ⟨52, .base 0x02060c63, .BTYPE (56,r 0,r 12,.BEQ), .BTYPE (56,r 0,r 12,.BEQ)⟩,
   ⟨56, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨60, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨64, .base 0x03200693, .ITYPE (50,r 0,r 13,.ADDI), .ITYPE (50,r 0,r 13,.ADDI)⟩,
   ⟨68, .base 0x00d60023, .STORE (0,r 13,r 12,1), .STORE (0,r 13,r 12,1)⟩,
   ⟨72, .base 0x00200693, .ITYPE (2,r 0,r 13,.ADDI), .ITYPE (2,r 0,r 13,.ADDI)⟩,
   ⟨76, .base 0x00d600a3, .STORE (1,r 13,r 12,1), .STORE (1,r 13,r 12,1)⟩,
   ⟨80, .base 0x05000693, .ITYPE (80,r 0,r 13,.ADDI), .ITYPE (80,r 0,r 13,.ADDI)⟩,
   ⟨84, .base 0x00d60123, .STORE (2,r 13,r 12,1), .STORE (2,r 13,r 12,1)⟩,
   ⟨88, .base 0x00100693, .ITYPE (1,r 0,r 13,.ADDI), .ITYPE (1,r 0,r 13,.ADDI)⟩,
   ⟨92, .base 0x00d601a3, .STORE (3,r 13,r 12,1), .STORE (3,r 13,r 12,1)⟩,
   ⟨96, .base 0x0285b683, .LOAD (40,r 11,r 13,false,8), .LOAD (40,r 11,r 13,false,8)⟩,
   ⟨100, .base 0x00d5b423, .STORE (8,r 13,r 11,8), .STORE (8,r 13,r 11,8)⟩,
   ⟨104, .base 0x829f70ef, .JAL (-34776,r 1), .JAL (-34776,r 1)⟩,
   ⟨108, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨112, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨116, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨120, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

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

def executableExtent : Nat := 124

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 14 => s.regs.get? .x14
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

def siteAt (index : Fin 31) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 31) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 31) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 31) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 31) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.GSSendExt.RISCV64
