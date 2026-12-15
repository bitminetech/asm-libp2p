import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.HeapFree

noncomputable section

namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
def sites : List Site :=
  [⟨0, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨4, .base 0x0c068463, .BTYPE (200,r 0,r 13,.BEQ), .BTYPE (200,r 0,r 13,.BEQ)⟩,
   ⟨8, .base 0x5b853603, .LOAD (1464,r 10,r 12,false,8), .LOAD (1464,r 10,r 12,false,8)⟩,
   ⟨12, .base 0x40c686b3, .RTYPE (r 12,r 13,r 13,.SUB), .RTYPE (r 12,r 13,r 13,.SUB)⟩,
   ⟨16, .base 0xff068693, .ITYPE (-16,r 13,r 13,.ADDI), .ITYPE (-16,r 13,r 13,.ADDI)⟩,
   ⟨20, .base 0x00c50633, .RTYPE (r 12,r 10,r 12,.ADD), .RTYPE (r 12,r 10,r 12,.ADD)⟩,
   ⟨24, .base 0x00d60333, .RTYPE (r 13,r 12,r 6,.ADD), .RTYPE (r 13,r 12,r 6,.ADD)⟩,
   ⟨28, .base 0x00033803, .LOAD (0,r 6,r 16,false,8), .LOAD (0,r 6,r 16,false,8)⟩,
   ⟨32, .compressed 0x4705, .C_LI (1,r 14), .ITYPE (1,r 0,r 14,.ADDI)⟩,
   ⟨34, .base 0x01071733, .RTYPE (r 16,r 14,r 14,.SLL), .RTYPE (r 16,r 14,r 14,.SLL)⟩,
   ⟨38, .base 0x7b853383, .LOAD (1976,r 10,r 7,false,8), .LOAD (1976,r 10,r 7,false,8)⟩,
   ⟨42, .base 0x40e383b3, .RTYPE (r 14,r 7,r 7,.SUB), .RTYPE (r 14,r 7,r 7,.SUB)⟩,
   ⟨46, .base 0x7a753c23, .STORE (1976,r 7,r 10,8), .STORE (1976,r 7,r 10,8)⟩,
   ⟨50, .base 0x5c053783, .LOAD (1472,r 10,r 15,false,8), .LOAD (1472,r 10,r 15,false,8)⟩,
   ⟨54, .base 0x63850893, .ITYPE (1592,r 10,r 17,.ADDI), .ITYPE (1592,r 10,r 17,.ADDI)⟩,
   ⟨58, .base 0x00381313, .SHIFTIOP (3,r 16,r 6,.SLLI), .SHIFTIOP (3,r 16,r 6,.SLLI)⟩,
   ⟨62, .base 0x006888b3, .RTYPE (r 6,r 17,r 17,.ADD), .RTYPE (r 6,r 17,r 17,.ADD)⟩,
   ⟨66, .compressed 0x4585, .C_LI (1,r 11), .ITYPE (1,r 0,r 11,.ADDI)⟩,
   ⟨68, .base 0x02059593, .SHIFTIOP (32,r 11,r 11,.SLLI), .SHIFTIOP (32,r 11,r 11,.SLLI)⟩,
   ⟨72, .base 0xfff00f13, .ITYPE (-1,r 0,r 30,.ADDI), .ITYPE (-1,r 0,r 30,.ADDI)⟩,
   ⟨76, .base 0x01058eb3, .RTYPE (r 16,r 11,r 29,.ADD), .RTYPE (r 16,r 11,r 29,.ADD)⟩,
   ⟨80, .base 0x04f70c63, .BTYPE (88,r 15,r 14,.BEQ), .BTYPE (88,r 15,r 14,.BEQ)⟩,
   ⟨84, .base 0x00e6c2b3, .RTYPE (r 14,r 13,r 5,.XOR), .RTYPE (r 14,r 13,r 5,.XOR)⟩,
   ⟨88, .base 0x00560333, .RTYPE (r 5,r 12,r 6,.ADD), .RTYPE (r 5,r 12,r 6,.ADD)⟩,
   ⟨92, .base 0x00033383, .LOAD (0,r 6,r 7,false,8), .LOAD (0,r 6,r 7,false,8)⟩,
   ⟨96, .base 0x05d39463, .BTYPE (72,r 29,r 7,.BNE), .BTYPE (72,r 29,r 7,.BNE)⟩,
   ⟨100, .base 0x00833383, .LOAD (8,r 6,r 7,false,8), .LOAD (8,r 6,r 7,false,8)⟩,
   ⟨104, .base 0x01033e03, .LOAD (16,r 6,r 28,false,8), .LOAD (16,r 6,r 28,false,8)⟩,
   ⟨108, .base 0x01033023, .STORE (0,r 16,r 6,8), .STORE (0,r 16,r 6,8)⟩,
   ⟨112, .base 0x01ee0863, .BTYPE (16,r 30,r 28,.BEQ), .BTYPE (16,r 30,r 28,.BEQ)⟩,
   ⟨116, .base 0x01c60333, .RTYPE (r 28,r 12,r 6,.ADD), .RTYPE (r 28,r 12,r 6,.ADD)⟩,
   ⟨120, .base 0x00733423, .STORE (8,r 7,r 6,8), .STORE (8,r 7,r 6,8)⟩,
   ⟨124, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨128, .base 0x0078b023, .STORE (0,r 7,r 17,8), .STORE (0,r 7,r 17,8)⟩,
   ⟨132, .base 0x01e38663, .BTYPE (12,r 30,r 7,.BEQ), .BTYPE (12,r 30,r 7,.BEQ)⟩,
   ⟨136, .base 0x00760333, .RTYPE (r 7,r 12,r 6,.ADD), .RTYPE (r 7,r 12,r 6,.ADD)⟩,
   ⟨140, .base 0x01c33823, .STORE (16,r 28,r 6,8), .STORE (16,r 28,r 6,8)⟩,
   ⟨144, .base 0x00d2f463, .BTYPE (8,r 13,r 5,.BGEU), .BTYPE (8,r 13,r 5,.BGEU)⟩,
   ⟨148, .base 0x00028693, .ITYPE (0,r 5,r 13,.ADDI), .ITYPE (0,r 5,r 13,.ADDI)⟩,
   ⟨152, .base 0x00e70733, .RTYPE (r 14,r 14,r 14,.ADD), .RTYPE (r 14,r 14,r 14,.ADD)⟩,
   ⟨156, .base 0x00180813, .ITYPE (1,r 16,r 16,.ADDI), .ITYPE (1,r 16,r 16,.ADDI)⟩,
   ⟨160, .base 0x00888893, .ITYPE (8,r 17,r 17,.ADDI), .ITYPE (8,r 17,r 17,.ADDI)⟩,
   ⟨164, .base 0xfa9ff06f, .JAL (-88,r 0), .JAL (-88,r 0)⟩,
   ⟨168, .base 0x00d60333, .RTYPE (r 13,r 12,r 6,.ADD), .RTYPE (r 13,r 12,r 6,.ADD)⟩,
   ⟨172, .base 0x0008b383, .LOAD (0,r 17,r 7,false,8), .LOAD (0,r 17,r 7,false,8)⟩,
   ⟨176, .base 0x01d33023, .STORE (0,r 29,r 6,8), .STORE (0,r 29,r 6,8)⟩,
   ⟨180, .base 0x00733423, .STORE (8,r 7,r 6,8), .STORE (8,r 7,r 6,8)⟩,
   ⟨184, .base 0x01e33823, .STORE (16,r 30,r 6,8), .STORE (16,r 30,r 6,8)⟩,
   ⟨188, .base 0x01e38663, .BTYPE (12,r 30,r 7,.BEQ), .BTYPE (12,r 30,r 7,.BEQ)⟩,
   ⟨192, .base 0x00760333, .RTYPE (r 7,r 12,r 6,.ADD), .RTYPE (r 7,r 12,r 6,.ADD)⟩,
   ⟨196, .base 0x00d33823, .STORE (16,r 13,r 6,8), .STORE (16,r 13,r 6,8)⟩,
   ⟨200, .base 0x00d8b023, .STORE (0,r 13,r 17,8), .STORE (0,r 13,r 17,8)⟩,
   ⟨204, .compressed 0x4501, .C_LI (0,r 10), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨206, .compressed 0x8082, .C_JR (r 1), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 210

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 17 => s.regs.get? .x17
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 5 => s.regs.get? .x5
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

def siteAt (index : Fin 54) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 54) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 54) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 54) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 54) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.HeapFree.RISCV64
