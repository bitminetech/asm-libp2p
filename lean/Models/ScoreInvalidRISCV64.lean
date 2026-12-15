import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ScoreInvalid

noncomputable section

namespace Libp2p.ScoreInvalid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0085b603, .LOAD (8,r 11,r 12,false,8), .LOAD (8,r 11,r 12,false,8)⟩,
   ⟨4, .base 0x39853683, .LOAD (920,r 10,r 13,false,8), .LOAD (920,r 10,r 13,false,8)⟩,
   ⟨8, .base 0x02068663, .BTYPE (44,r 0,r 13,.BEQ), .BTYPE (44,r 0,r 13,.BEQ)⟩,
   ⟨12, .base 0x54053683, .LOAD (1344,r 10,r 13,false,8), .LOAD (1344,r 10,r 13,false,8)⟩,
   ⟨16, .base 0x1c800713, .ITYPE (456,r 0,r 14,.ADDI), .ITYPE (456,r 0,r 14,.ADDI)⟩,
   ⟨20, .base 0x02e60733, .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨24, .base 0x00d706b3, .RTYPE (r 13,r 14,r 13,.ADD), .RTYPE (r 13,r 14,r 13,.ADD)⟩,
   ⟨28, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨32, .base 0x0006b703, .LOAD (0,r 13,r 14,false,8), .LOAD (0,r 13,r 14,false,8)⟩,
   ⟨36, .base 0x00070863, .BTYPE (16,r 0,r 14,.BEQ), .BTYPE (16,r 0,r 14,.BEQ)⟩,
   ⟨40, .base 0x0086b703, .LOAD (8,r 13,r 14,false,8), .LOAD (8,r 13,r 14,false,8)⟩,
   ⟨44, .base 0x00277713, .ITYPE (2,r 14,r 14,.ANDI), .ITYPE (2,r 14,r 14,.ANDI)⟩,
   ⟨48, .base 0x00071663, .BTYPE (12,r 0,r 14,.BNE), .BTYPE (12,r 0,r 14,.BNE)⟩,
   ⟨52, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨56, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩,
   ⟨60, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨64, .base 0x54853703, .LOAD (1352,r 10,r 14,false,8), .LOAD (1352,r 10,r 14,false,8)⟩,
   ⟨68, .base 0x02e686b3, .MUL (r 14,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨72, .base 0x00c68633, .RTYPE (r 12,r 13,r 12,.ADD), .RTYPE (r 12,r 13,r 12,.ADD)⟩,
   ⟨76, .base 0x55053683, .LOAD (1360,r 10,r 13,false,8), .LOAD (1360,r 10,r 13,false,8)⟩,
   ⟨80, .base 0x04000713, .ITYPE (64,r 0,r 14,.ADDI), .ITYPE (64,r 0,r 14,.ADDI)⟩,
   ⟨84, .base 0x02e60733, .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 12,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨88, .base 0x00d706b3, .RTYPE (r 13,r 14,r 13,.ADD), .RTYPE (r 13,r 14,r 13,.ADD)⟩,
   ⟨92, .base 0x00d50533, .RTYPE (r 13,r 10,r 10,.ADD), .RTYPE (r 13,r 10,r 10,.ADD)⟩,
   ⟨96, .base 0x03050513, .ITYPE (48,r 10,r 10,.ADDI), .ITYPE (48,r 10,r 10,.ADDI)⟩,
   ⟨100, .base 0x01058593, .ITYPE (16,r 11,r 11,.ADDI), .ITYPE (16,r 11,r 11,.ADDI)⟩]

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

end Libp2p.ScoreInvalid.RISCV64
