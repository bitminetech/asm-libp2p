import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.MsTake

noncomputable section

namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00863683, .LOAD (8,r 12,r 13,false,8), .LOAD (8,r 12,r 13,false,8)⟩,
   ⟨4, .base 0x00d585b3, .RTYPE (r 13,r 11,r 11,.ADD), .RTYPE (r 13,r 11,r 11,.ADD)⟩,
   ⟨8, .base 0x01063783, .LOAD (16,r 12,r 15,false,8), .LOAD (16,r 12,r 15,false,8)⟩,
   ⟨12, .base 0x00063803, .LOAD (0,r 12,r 16,false,8), .LOAD (0,r 12,r 16,false,8)⟩,
   ⟨16, .base 0x00853703, .LOAD (8,r 10,r 14,false,8), .LOAD (8,r 10,r 14,false,8)⟩,
   ⟨20, .base 0x01850893, .ITYPE (24,r 10,r 17,.ADDI), .ITYPE (24,r 10,r 17,.ADDI)⟩,
   ⟨24, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨28, .base 0x00a00e93, .ITYPE (10,r 0,r 29,.ADDI), .ITYPE (10,r 0,r 29,.ADDI)⟩,
   ⟨32, .base 0x0af6f263, .BTYPE (164,r 15,r 13,.BGEU), .BTYPE (164,r 15,r 13,.BGEU)⟩,
   ⟨36, .base 0x0b077463, .BTYPE (168,r 16,r 14,.BGEU), .BTYPE (168,r 16,r 14,.BGEU)⟩,
   ⟨40, .base 0x00d58e33, .RTYPE (r 13,r 11,r 28,.ADD), .RTYPE (r 13,r 11,r 28,.ADD)⟩,
   ⟨44, .base 0x000e4e03, .LOAD (0,r 28,r 28,true,1), .LOAD (0,r 28,r 28,true,1)⟩,
   ⟨48, .base 0x00e88f33, .RTYPE (r 14,r 17,r 30,.ADD), .RTYPE (r 14,r 17,r 30,.ADD)⟩,
   ⟨52, .base 0x01cf0023, .STORE (0,r 28,r 30,1), .STORE (0,r 28,r 30,1)⟩,
   ⟨56, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨60, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨64, .base 0x00e53423, .STORE (8,r 14,r 10,8), .STORE (8,r 14,r 10,8)⟩,
   ⟨68, .base 0x00000293, .ITYPE (0,r 0,r 5,.ADDI), .ITYPE (0,r 0,r 5,.ADDI)⟩,
   ⟨72, .base 0x00000313, .ITYPE (0,r 0,r 6,.ADDI), .ITYPE (0,r 0,r 6,.ADDI)⟩,
   ⟨76, .base 0x00000393, .ITYPE (0,r 0,r 7,.ADDI), .ITYPE (0,r 0,r 7,.ADDI)⟩,
   ⟨80, .base 0xfce2f8e3, .BTYPE (8144,r 14,r 5,.BGEU), .BTYPE (8144,r 14,r 5,.BGEU)⟩,
   ⟨84, .base 0x00588e33, .RTYPE (r 5,r 17,r 28,.ADD), .RTYPE (r 5,r 17,r 28,.ADD)⟩,
   ⟨88, .base 0x000e4e03, .LOAD (0,r 28,r 28,true,1), .LOAD (0,r 28,r 28,true,1)⟩,
   ⟨92, .base 0x00128293, .ITYPE (1,r 5,r 5,.ADDI), .ITYPE (1,r 5,r 5,.ADDI)⟩,
   ⟨96, .base 0x03d28063, .BTYPE (32,r 29,r 5,.BEQ), .BTYPE (32,r 29,r 5,.BEQ)⟩,
   ⟨100, .base 0x07fe7f13, .ITYPE (127,r 28,r 30,.ANDI), .ITYPE (127,r 28,r 30,.ANDI)⟩,
   ⟨104, .base 0x006f1f33, .RTYPE (r 6,r 30,r 30,.SLL), .RTYPE (r 6,r 30,r 30,.SLL)⟩,
   ⟨108, .base 0x01e383b3, .RTYPE (r 30,r 7,r 7,.ADD), .RTYPE (r 30,r 7,r 7,.ADD)⟩,
   ⟨112, .base 0x00730313, .ITYPE (7,r 6,r 6,.ADDI), .ITYPE (7,r 6,r 6,.ADDI)⟩,
   ⟨116, .base 0x080e7e13, .ITYPE (128,r 28,r 28,.ANDI), .ITYPE (128,r 28,r 28,.ANDI)⟩,
   ⟨120, .base 0xfc0e1ce3, .BTYPE (8152,r 0,r 28,.BNE), .BTYPE (8152,r 0,r 28,.BNE)⟩,
   ⟨124, .base 0x01c0006f, .JAL (28,r 0), .JAL (28,r 0)⟩,
   ⟨128, .base 0x000e0c63, .BTYPE (24,r 0,r 28,.BEQ), .BTYPE (24,r 0,r 28,.BEQ)⟩,
   ⟨132, .base 0x0fee7e13, .ITYPE (254,r 28,r 28,.ANDI), .ITYPE (254,r 28,r 28,.ANDI)⟩,
   ⟨136, .base 0x08000f13, .ITYPE (128,r 0,r 30,.ADDI), .ITYPE (128,r 0,r 30,.ADDI)⟩,
   ⟨140, .base 0x05ee1063, .BTYPE (64,r 30,r 28,.BNE), .BTYPE (64,r 30,r 28,.BNE)⟩,
   ⟨144, .base 0xf9d708e3, .BTYPE (8080,r 29,r 14,.BEQ), .BTYPE (8080,r 29,r 14,.BEQ)⟩,
   ⟨148, .base 0x0380006f, .JAL (56,r 0), .JAL (56,r 0)⟩,
   ⟨152, .base 0x02038a63, .BTYPE (52,r 0,r 7,.BEQ), .BTYPE (52,r 0,r 7,.BEQ)⟩,
   ⟨156, .base 0x40580e33, .RTYPE (r 5,r 16,r 28,.SUB), .RTYPE (r 5,r 16,r 28,.SUB)⟩,
   ⟨160, .base 0x027e6663, .BTYPE (44,r 7,r 28,.BLTU), .BTYPE (44,r 7,r 28,.BLTU)⟩,
   ⟨164, .base 0x00538e33, .RTYPE (r 5,r 7,r 28,.ADD), .RTYPE (r 5,r 7,r 28,.ADD)⟩,
   ⟨168, .base 0xf7c76ce3, .BTYPE (8056,r 28,r 14,.BLTU), .BTYPE (8056,r 28,r 14,.BLTU)⟩,
   ⟨172, .base 0x00553823, .STORE (16,r 5,r 10,8), .STORE (16,r 5,r 10,8)⟩,
   ⟨176, .base 0x00e50e33, .RTYPE (r 14,r 10,r 28,.ADD), .RTYPE (r 14,r 10,r 28,.ADD)⟩,
   ⟨180, .base 0x017e4e03, .LOAD (23,r 28,r 28,true,1), .LOAD (23,r 28,r 28,true,1)⟩,
   ⟨184, .base 0x01de1a63, .BTYPE (20,r 29,r 28,.BNE), .BTYPE (20,r 29,r 28,.BNE)⟩,
   ⟨188, .base 0x00100f93, .ITYPE (1,r 0,r 31,.ADDI), .ITYPE (1,r 0,r 31,.ADDI)⟩,
   ⟨192, .base 0x0100006f, .JAL (16,r 0), .JAL (16,r 0)⟩,
   ⟨196, .base 0x00000f93, .ITYPE (0,r 0,r 31,.ADDI), .ITYPE (0,r 0,r 31,.ADDI)⟩,
   ⟨200, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨204, .base 0x00200f93, .ITYPE (2,r 0,r 31,.ADDI), .ITYPE (2,r 0,r 31,.ADDI)⟩,
   ⟨208, .base 0x00d63c23, .STORE (24,r 13,r 12,8), .STORE (24,r 13,r 12,8)⟩,
   ⟨212, .base 0x03f63023, .STORE (32,r 31,r 12,8), .STORE (32,r 31,r 12,8)⟩,
   ⟨216, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨220, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 224

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 28 => s.regs.get? .x28
  | .Regidx 30 => s.regs.get? .x30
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

def siteAt (index : Fin 56) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 56) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 56) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 56) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 56) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.MsTake.RISCV64
