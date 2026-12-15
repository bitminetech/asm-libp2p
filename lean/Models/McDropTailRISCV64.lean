import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.McDropTail

noncomputable section

namespace Libp2p.McDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfe010113, .ITYPE (-32,r 2,r 2,.ADDI), .ITYPE (-32,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113c23, .STORE (24,r 1,r 2,8), .STORE (24,r 1,r 2,8)⟩,
   ⟨8, .base 0x61053283, .LOAD (1552,r 10,r 5,false,8), .LOAD (1552,r 10,r 5,false,8)⟩,
   ⟨12, .base 0x00029663, .BTYPE (12,r 0,r 5,.BNE), .BTYPE (12,r 0,r 5,.BNE)⟩,
   ⟨16, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨20, .base 0x0480006f, .JAL (72,r 0), .JAL (72,r 0)⟩,
   ⟨24, .base 0x00a13023, .STORE (0,r 10,r 2,8), .STORE (0,r 10,r 2,8)⟩,
   ⟨28, .base 0x00b13423, .STORE (8,r 11,r 2,8), .STORE (8,r 11,r 2,8)⟩,
   ⟨32, .base 0xed1f60ef, .JAL (-37168,r 1), .JAL (-37168,r 1)⟩,
   ⟨36, .base 0x00013503, .LOAD (0,r 2,r 10,false,8), .LOAD (0,r 2,r 10,false,8)⟩,
   ⟨40, .base 0x00813583, .LOAD (8,r 2,r 11,false,8), .LOAD (8,r 2,r 11,false,8)⟩,
   ⟨44, .base 0x0205b283, .LOAD (32,r 11,r 5,false,8), .LOAD (32,r 11,r 5,false,8)⟩,
   ⟨48, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨52, .base 0x0402b423, .STORE (72,r 0,r 5,8), .STORE (72,r 0,r 5,8)⟩,
   ⟨56, .base 0x61053283, .LOAD (1552,r 10,r 5,false,8), .LOAD (1552,r 10,r 5,false,8)⟩,
   ⟨60, .base 0xfff28293, .ITYPE (-1,r 5,r 5,.ADDI), .ITYPE (-1,r 5,r 5,.ADDI)⟩,
   ⟨64, .base 0x60553823, .STORE (1552,r 5,r 10,8), .STORE (1552,r 5,r 10,8)⟩,
   ⟨68, .base 0x57053603, .LOAD (1392,r 10,r 12,false,8), .LOAD (1392,r 10,r 12,false,8)⟩,
   ⟨72, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨76, .base 0x58053283, .LOAD (1408,r 10,r 5,false,8), .LOAD (1408,r 10,r 5,false,8)⟩,
   ⟨80, .base 0x00550533, .RTYPE (r 5,r 10,r 10,.ADD), .RTYPE (r 5,r 10,r 10,.ADD)⟩,
   ⟨84, .base 0x00858593, .ITYPE (8,r 11,r 11,.ADDI), .ITYPE (8,r 11,r 11,.ADDI)⟩,
   ⟨88, .base 0xa39ff0ef, .JAL (-1480,r 1), .JAL (-1480,r 1)⟩,
   ⟨92, .base 0x01813083, .LOAD (24,r 2,r 1,false,8), .LOAD (24,r 2,r 1,false,8)⟩,
   ⟨96, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨100, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 104

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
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

def siteAt (index : Fin 26) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 26) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 26) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 26) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 26) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.McDropTail.RISCV64
