import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamQueue

noncomputable section

namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfe010113, .ITYPE (-32,r 2,r 2,.ADDI), .ITYPE (-32,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113c23, .STORE (24,r 1,r 2,8), .STORE (24,r 1,r 2,8)⟩,
   ⟨8, .base 0x0085b283, .LOAD (8,r 11,r 5,false,8), .LOAD (8,r 11,r 5,false,8)⟩,
   ⟨12, .base 0x08028063, .BTYPE (128,r 0,r 5,.BEQ), .BTYPE (128,r 0,r 5,.BEQ)⟩,
   ⟨16, .base 0x00a13023, .STORE (0,r 10,r 2,8), .STORE (0,r 10,r 2,8)⟩,
   ⟨20, .base 0x00b13423, .STORE (8,r 11,r 2,8), .STORE (8,r 11,r 2,8)⟩,
   ⟨24, .base 0x00c13823, .STORE (16,r 12,r 2,8), .STORE (16,r 12,r 2,8)⟩,
   ⟨28, .base 0xef5ff0ef, .JAL (-268,r 1), .JAL (-268,r 1)⟩,
   ⟨32, .base 0x00013503, .LOAD (0,r 2,r 10,false,8), .LOAD (0,r 2,r 10,false,8)⟩,
   ⟨36, .base 0x00813583, .LOAD (8,r 2,r 11,false,8), .LOAD (8,r 2,r 11,false,8)⟩,
   ⟨40, .base 0x01013603, .LOAD (16,r 2,r 12,false,8), .LOAD (16,r 2,r 12,false,8)⟩,
   ⟨44, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨48, .base 0x06068263, .BTYPE (100,r 0,r 13,.BEQ), .BTYPE (100,r 0,r 13,.BEQ)⟩,
   ⟨52, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨56, .base 0x00e50733, .RTYPE (r 14,r 10,r 14,.ADD), .RTYPE (r 14,r 10,r 14,.ADD)⟩,
   ⟨60, .base 0x0085b783, .LOAD (8,r 11,r 15,false,8), .LOAD (8,r 11,r 15,false,8)⟩,
   ⟨64, .base 0x06073803, .LOAD (96,r 14,r 16,false,8), .LOAD (96,r 14,r 16,false,8)⟩,
   ⟨68, .base 0x06873883, .LOAD (104,r 14,r 17,false,8), .LOAD (104,r 14,r 17,false,8)⟩,
   ⟨72, .base 0xfff00293, .ITYPE (-1,r 0,r 5,.ADDI), .ITYPE (-1,r 0,r 5,.ADDI)⟩,
   ⟨76, .base 0x00581663, .BTYPE (12,r 5,r 16,.BNE), .BTYPE (12,r 5,r 16,.BNE)⟩,
   ⟨80, .base 0x04d73c23, .STORE (88,r 13,r 14,8), .STORE (88,r 13,r 14,8)⟩,
   ⟨84, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨88, .base 0x01050833, .RTYPE (r 16,r 10,r 16,.ADD), .RTYPE (r 16,r 10,r 16,.ADD)⟩,
   ⟨92, .base 0x00d83023, .STORE (0,r 13,r 16,8), .STORE (0,r 13,r 16,8)⟩,
   ⟨96, .base 0x06d73023, .STORE (96,r 13,r 14,8), .STORE (96,r 13,r 14,8)⟩,
   ⟨100, .base 0x00f888b3, .RTYPE (r 15,r 17,r 17,.ADD), .RTYPE (r 15,r 17,r 17,.ADD)⟩,
   ⟨104, .base 0x07173423, .STORE (104,r 17,r 14,8), .STORE (104,r 17,r 14,8)⟩,
   ⟨108, .base 0x00d506b3, .RTYPE (r 13,r 10,r 13,.ADD), .RTYPE (r 13,r 10,r 13,.ADD)⟩,
   ⟨112, .base 0x01868693, .ITYPE (24,r 13,r 13,.ADDI), .ITYPE (24,r 13,r 13,.ADDI)⟩,
   ⟨116, .base 0x00064703, .LOAD (0,r 12,r 14,true,1), .LOAD (0,r 12,r 14,true,1)⟩,
   ⟨120, .base 0x00e68023, .STORE (0,r 14,r 13,1), .STORE (0,r 14,r 13,1)⟩,
   ⟨124, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨128, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨132, .base 0xfff78793, .ITYPE (-1,r 15,r 15,.ADDI), .ITYPE (-1,r 15,r 15,.ADDI)⟩,
   ⟨136, .base 0xfe0796e3, .BTYPE (-20,r 0,r 15,.BNE), .BTYPE (-20,r 0,r 15,.BNE)⟩,
   ⟨140, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨144, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨148, .base 0x00100513, .ITYPE (1,r 0,r 10,.ADDI), .ITYPE (1,r 0,r 10,.ADDI)⟩,
   ⟨152, .base 0x01813083, .LOAD (24,r 2,r 1,false,8), .LOAD (24,r 2,r 1,false,8)⟩,
   ⟨156, .base 0x02010113, .ITYPE (32,r 2,r 2,.ADDI), .ITYPE (32,r 2,r 2,.ADDI)⟩,
   ⟨160, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 164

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
  | .Regidx 16 => s.regs.get? .x16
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

def siteAt (index : Fin 41) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 41) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 41) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 41) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 41) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamQueue.RISCV64
