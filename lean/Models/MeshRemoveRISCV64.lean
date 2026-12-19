import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.MeshRemove

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.MeshRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfe010113, .ITYPE (4064,r 2,r 2,.ADDI), .ITYPE (4064,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113c23, .STORE (24,r 1,r 2,8), .STORE (24,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13023, .STORE (0,r 10,r 2,8), .STORE (0,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13423, .STORE (8,r 11,r 2,8), .STORE (8,r 11,r 2,8)⟩,
   ⟨16, .base 0x2c0050ef, .JAL (21184,r 1), .JAL (21184,r 1)⟩,
   ⟨20, .base 0x00013603, .LOAD (0,r 2,r 12,false,8), .LOAD (0,r 2,r 12,false,8)⟩,
   ⟨24, .base 0x00813683, .LOAD (8,r 2,r 13,false,8), .LOAD (8,r 2,r 13,false,8)⟩,
   ⟨28, .base 0x00063283, .LOAD (0,r 12,r 5,false,8), .LOAD (0,r 12,r 5,false,8)⟩,
   ⟨32, .base 0xffd2f293, .ITYPE (4093,r 5,r 5,.ANDI), .ITYPE (4093,r 5,r 5,.ANDI)⟩,
   ⟨36, .base 0x00563023, .STORE (0,r 5,r 12,8), .STORE (0,r 5,r 12,8)⟩,
   ⟨40, .base 0x1206b283, .LOAD (288,r 13,r 5,false,8), .LOAD (288,r 13,r 5,false,8)⟩,
   ⟨44, .base 0xfff28293, .ITYPE (4095,r 5,r 5,.ADDI), .ITYPE (4095,r 5,r 5,.ADDI)⟩,
   ⟨48, .base 0x1256b023, .STORE (288,r 5,r 13,8), .STORE (288,r 5,r 13,8)⟩,
   ⟨52, .base 0x01813083, .LOAD (24,r 2,r 1,false,8), .LOAD (24,r 2,r 1,false,8)⟩,
   ⟨56, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨60, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xfe010113,0x00113c23,0x00a13023,0x00b13423,0x2c0050ef,0x00013603,0x00813683,0x00063283,0xffd2f293,0x00563023,0x1206b283,0xfff28293,0x1256b023,0x01813083,0x02010113,0x00008067]

def image : List (BitVec 8) :=
  words.flatMap (fun w => (YamuxHeader.RISCV64.Encoding.base w).bytes)

theorem imagePartition : sites.flatMap (·.encoding.bytes) = image := by
  decide +kernel

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .CSRReg (1, source, .Regidx 0, .CSRRS) => Libp2p.RISCV64.FFlags.csrSetFFlags source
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

def executableExtent : Nat := 64

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 17 => s.regs.get? .x17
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

def siteAt (index : Fin 16) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 16) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 16) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 16) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 16) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.MeshRemove.RISCV64
