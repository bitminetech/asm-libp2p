import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.GossipOutReady

noncomputable section

namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf8010113, .ITYPE (3968,r 2,r 2,.ADDI), .ITYPE (3968,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13423, .STORE (8,r 10,r 2,8), .STORE (8,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨16, .base 0x0105b603, .LOAD (16,r 11,r 12,false,8), .LOAD (16,r 11,r 12,false,8)⟩,
   ⟨20, .base 0x04c13c23, .STORE (88,r 12,r 2,8), .STORE (88,r 12,r 2,8)⟩,
   ⟨24, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨28, .base 0x04863683, .LOAD (72,r 12,r 13,false,8), .LOAD (72,r 12,r 13,false,8)⟩,
   ⟨32, .base 0x0185b703, .LOAD (24,r 11,r 14,false,8), .LOAD (24,r 11,r 14,false,8)⟩,
   ⟨36, .base 0x00e6e6b3, .RTYPE (r 14,r 13,r 13,.OR), .RTYPE (r 14,r 13,r 13,.OR)⟩,
   ⟨40, .base 0x04d63423, .STORE (72,r 13,r 12,8), .STORE (72,r 13,r 12,8)⟩,
   ⟨44, .base 0x0205b683, .LOAD (32,r 11,r 13,false,8), .LOAD (32,r 11,r 13,false,8)⟩,
   ⟨48, .base 0x00068663, .BTYPE (12,r 0,r 13,.BEQ), .BTYPE (12,r 0,r 13,.BEQ)⟩,
   ⟨52, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨56, .base 0x319070ef, .JAL (31512,r 1), .JAL (31512,r 1)⟩,
   ⟨60, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨64, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨68, .base 0x0005b603, .LOAD (0,r 11,r 12,false,8), .LOAD (0,r 11,r 12,false,8)⟩,
   ⟨72, .base 0x06070a63, .BTYPE (116,r 0,r 14,.BEQ), .BTYPE (116,r 0,r 14,.BEQ)⟩,
   ⟨76, .base 0x06c13023, .STORE (96,r 12,r 2,8), .STORE (96,r 12,r 2,8)⟩,
   ⟨80, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨84, .base 0x00c50533, .RTYPE (r 12,r 10,r 10,.ADD), .RTYPE (r 12,r 10,r 10,.ADD)⟩,
   ⟨88, .base 0x1c860613, .ITYPE (456,r 12,r 12,.ADDI), .ITYPE (456,r 12,r 12,.ADDI)⟩,
   ⟨92, .base 0xfff70713, .ITYPE (4095,r 14,r 14,.ADDI), .ITYPE (4095,r 14,r 14,.ADDI)⟩,
   ⟨96, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨100, .base 0x02e13023, .STORE (32,r 14,r 2,8), .STORE (32,r 14,r 2,8)⟩,
   ⟨104, .base 0x0105b683, .LOAD (16,r 11,r 13,false,8), .LOAD (16,r 11,r 13,false,8)⟩,
   ⟨108, .base 0x04d13c23, .STORE (88,r 13,r 2,8), .STORE (88,r 13,r 2,8)⟩,
   ⟨112, .base 0x00100693, .ITYPE (1,r 0,r 13,.ADDI), .ITYPE (1,r 0,r 13,.ADDI)⟩,
   ⟨116, .base 0x06d13423, .STORE (104,r 13,r 2,8), .STORE (104,r 13,r 2,8)⟩,
   ⟨120, .base 0x00053783, .LOAD (0,r 10,r 15,false,8), .LOAD (0,r 10,r 15,false,8)⟩,
   ⟨124, .base 0x00853803, .LOAD (8,r 10,r 16,false,8), .LOAD (8,r 10,r 16,false,8)⟩,
   ⟨128, .base 0x00285893, .SHIFTIOP (2,r 16,r 17,.SRLI), .SHIFTIOP (2,r 16,r 17,.SRLI)⟩,
   ⟨132, .base 0x00d8f8b3, .RTYPE (r 13,r 17,r 17,.AND), .RTYPE (r 13,r 17,r 17,.AND)⟩,
   ⟨136, .base 0x07113823, .STORE (112,r 17,r 2,8), .STORE (112,r 17,r 2,8)⟩,
   ⟨140, .base 0x00385893, .SHIFTIOP (3,r 16,r 17,.SRLI), .SHIFTIOP (3,r 16,r 17,.SRLI)⟩,
   ⟨144, .base 0x00d8f8b3, .RTYPE (r 13,r 17,r 17,.AND), .RTYPE (r 13,r 17,r 17,.AND)⟩,
   ⟨148, .base 0x07113c23, .STORE (120,r 17,r 2,8), .STORE (120,r 17,r 2,8)⟩,
   ⟨152, .base 0x0107f6b3, .RTYPE (r 16,r 15,r 13,.AND), .RTYPE (r 16,r 15,r 13,.AND)⟩,
   ⟨156, .base 0x00068863, .BTYPE (16,r 0,r 13,.BEQ), .BTYPE (16,r 0,r 13,.BEQ)⟩,
   ⟨160, .base 0x00813503, .LOAD (8,r 2,r 10,false,8), .LOAD (8,r 2,r 10,false,8)⟩,
   ⟨164, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨168, .base 0xc98ff0ef, .JAL (2094232,r 1), .JAL (2094232,r 1)⟩,
   ⟨172, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨176, .base 0x02013703, .LOAD (32,r 2,r 14,false,8), .LOAD (32,r 2,r 14,false,8)⟩,
   ⟨180, .base 0x01013583, .LOAD (16,r 2,r 11,false,8), .LOAD (16,r 2,r 11,false,8)⟩,
   ⟨184, .base 0xf91ff06f, .JAL (2097040,r 0), .JAL (2097040,r 0)⟩,
   ⟨188, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨192, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨196, .base 0x08010113, .ITYPE (128,r 2,r 2,.ADDI), .ITYPE (128,r 2,r 2,.ADDI)⟩,
   ⟨200, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 204

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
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

def siteAt (index : Fin 51) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 51) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 51) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 51) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 51) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.GossipOutReady.RISCV64
