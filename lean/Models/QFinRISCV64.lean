import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.QFin

noncomputable section

namespace Libp2p.QFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x01063603, .LOAD (16,r 12,r 12,false,8), .LOAD (16,r 12,r 12,false,8)⟩,
   ⟨4, .base 0x02061693, .SHIFTIOP (32,r 12,r 13,.SLLI), .SHIFTIOP (32,r 12,r 13,.SLLI)⟩,
   ⟨8, .base 0x0206d693, .SHIFTIOP (32,r 13,r 13,.SRLI), .SHIFTIOP (32,r 13,r 13,.SRLI)⟩,
   ⟨12, .base 0x52853703, .LOAD (1320,r 10,r 14,false,8), .LOAD (1320,r 10,r 14,false,8)⟩,
   ⟨16, .base 0x04e6f263, .BTYPE (68,r 14,r 13,.BGEU), .BTYPE (68,r 14,r 13,.BGEU)⟩,
   ⟨20, .base 0x5d053783, .LOAD (1488,r 10,r 15,false,8), .LOAD (1488,r 10,r 15,false,8)⟩,
   ⟨24, .base 0x00f507b3, .RTYPE (r 15,r 10,r 15,.ADD), .RTYPE (r 15,r 10,r 15,.ADD)⟩,
   ⟨28, .base 0x00269693, .SHIFTIOP (2,r 13,r 13,.SLLI), .SHIFTIOP (2,r 13,r 13,.SLLI)⟩,
   ⟨32, .base 0x00d787b3, .RTYPE (r 13,r 15,r 15,.ADD), .RTYPE (r 13,r 15,r 15,.ADD)⟩,
   ⟨36, .base 0x0007e683, .LOAD (0,r 15,r 13,true,4), .LOAD (0,r 15,r 13,true,4)⟩,
   ⟨40, .base 0x02e6f663, .BTYPE (44,r 14,r 13,.BGEU), .BTYPE (44,r 14,r 13,.BGEU)⟩,
   ⟨44, .base 0x52053703, .LOAD (1312,r 10,r 14,false,8), .LOAD (1312,r 10,r 14,false,8)⟩,
   ⟨48, .base 0x17000793, .ITYPE (368,r 0,r 15,.ADDI), .ITYPE (368,r 0,r 15,.ADDI)⟩,
   ⟨52, .base 0x02f687b3, .MUL (r 15,r 13,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 13,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨56, .base 0x00e787b3, .RTYPE (r 14,r 15,r 15,.ADD), .RTYPE (r 14,r 15,r 15,.ADD)⟩,
   ⟨60, .base 0x00f50533, .RTYPE (r 15,r 10,r 10,.ADD), .RTYPE (r 15,r 10,r 10,.ADD)⟩,
   ⟨64, .base 0x00053703, .LOAD (0,r 10,r 14,false,8), .LOAD (0,r 10,r 14,false,8)⟩,
   ⟨68, .base 0x02075793, .SHIFTIOP (32,r 14,r 15,.SRLI), .SHIFTIOP (32,r 14,r 15,.SRLI)⟩,
   ⟨72, .base 0x00078663, .BTYPE (12,r 0,r 15,.BEQ), .BTYPE (12,r 0,r 15,.BEQ)⟩,
   ⟨76, .base 0x01053783, .LOAD (16,r 10,r 15,false,8), .LOAD (16,r 10,r 15,false,8)⟩,
   ⟨80, .base 0x00c78663, .BTYPE (12,r 12,r 15,.BEQ), .BTYPE (12,r 12,r 15,.BEQ)⟩,
   ⟨84, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨88, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨92, .base 0x02071713, .SHIFTIOP (32,r 14,r 14,.SLLI), .SHIFTIOP (32,r 14,r 14,.SLLI)⟩,
   ⟨96, .base 0x00d762b3, .RTYPE (r 13,r 14,r 5,.OR), .RTYPE (r 13,r 14,r 5,.OR)⟩]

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

def executableExtent : Nat := 100

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 15 => s.regs.get? .x15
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

def siteAt (index : Fin 25) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 25) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 25) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.QFin.RISCV64
