import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.IdxDel

noncomputable section

namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨4, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨8, .base 0x0105b783, .LOAD (16,r 11,r 15,false,8), .LOAD (16,r 11,r 15,false,8)⟩,
   ⟨12, .base 0x00068813, .ITYPE (0,r 13,r 16,.ADDI), .ITYPE (0,r 13,r 16,.ADDI)⟩,
   ⟨16, .base 0x00070293, .ITYPE (0,r 14,r 5,.ADDI), .ITYPE (0,r 14,r 5,.ADDI)⟩,
   ⟨20, .base 0x02f28333, .MUL (r 15,r 5,r 6,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 5,r 6,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨24, .base 0x00c30333, .RTYPE (r 12,r 6,r 6,.ADD), .RTYPE (r 12,r 6,r 6,.ADD)⟩,
   ⟨28, .base 0x00033383, .LOAD (0,r 6,r 7,false,8), .LOAD (0,r 6,r 7,false,8)⟩,
   ⟨32, .base 0x00830313, .ITYPE (8,r 6,r 6,.ADDI), .ITYPE (8,r 6,r 6,.ADDI)⟩,
   ⟨36, .base 0xffcbfe37, .UTYPE (0xffcbf,r 28,.LUI), .UTYPE (0xffcbf,r 28,.LUI)⟩,
   ⟨40, .base 0x29de0e13, .ITYPE (669,r 28,r 28,.ADDI), .ITYPE (669,r 28,r 28,.ADDI)⟩,
   ⟨44, .base 0x00ee1e13, .SHIFTIOP (14,r 28,r 28,.SLLI), .SHIFTIOP (14,r 28,r 28,.SLLI)⟩,
   ⟨48, .base 0x921e0e13, .ITYPE (-1759,r 28,r 28,.ADDI), .ITYPE (-1759,r 28,r 28,.ADDI)⟩,
   ⟨52, .base 0x00de1e13, .SHIFTIOP (13,r 28,r 28,.SLLI), .SHIFTIOP (13,r 28,r 28,.SLLI)⟩,
   ⟨56, .base 0x111e0e13, .ITYPE (273,r 28,r 28,.ADDI), .ITYPE (273,r 28,r 28,.ADDI)⟩,
   ⟨60, .base 0x00de1e13, .SHIFTIOP (13,r 28,r 28,.SLLI), .SHIFTIOP (13,r 28,r 28,.SLLI)⟩,
   ⟨64, .base 0x325e0e13, .ITYPE (805,r 28,r 28,.ADDI), .ITYPE (805,r 28,r 28,.ADDI)⟩,
   ⟨68, .base 0x00100e93, .ITYPE (1,r 0,r 29,.ADDI), .ITYPE (1,r 0,r 29,.ADDI)⟩,
   ⟨72, .base 0x028e9e93, .SHIFTIOP (40,r 29,r 29,.SLLI), .SHIFTIOP (40,r 29,r 29,.SLLI)⟩,
   ⟨76, .base 0x1b3e8e93, .ITYPE (435,r 29,r 29,.ADDI), .ITYPE (435,r 29,r 29,.ADDI)⟩,
   ⟨80, .base 0x00038e63, .BTYPE (28,r 0,r 7,.BEQ), .BTYPE (28,r 0,r 7,.BEQ)⟩,
   ⟨84, .base 0x00034f03, .LOAD (0,r 6,r 30,true,1), .LOAD (0,r 6,r 30,true,1)⟩,
   ⟨88, .base 0x01ee4e33, .RTYPE (r 30,r 28,r 28,.XOR), .RTYPE (r 30,r 28,r 28,.XOR)⟩,
   ⟨92, .base 0x03de0e33, .MUL (r 29,r 28,r 28,⟨.Low,.Signed,.Signed⟩), .MUL (r 29,r 28,r 28,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨96, .base 0x00130313, .ITYPE (1,r 6,r 6,.ADDI), .ITYPE (1,r 6,r 6,.ADDI)⟩,
   ⟨100, .base 0xfff38393, .ITYPE (-1,r 7,r 7,.ADDI), .ITYPE (-1,r 7,r 7,.ADDI)⟩,
   ⟨104, .base 0xfe9ff06f, .JAL (-24,r 0), .JAL (-24,r 0)⟩,
   ⟨108, .base 0x00000313, .ITYPE (0,r 0,r 6,.ADDI), .ITYPE (0,r 0,r 6,.ADDI)⟩,
   ⟨112, .base 0x04000393, .ITYPE (64,r 0,r 7,.ADDI), .ITYPE (64,r 0,r 7,.ADDI)⟩,
   ⟨116, .base 0x03fe5e93, .SHIFTIOP (63,r 28,r 29,.SRLI), .SHIFTIOP (63,r 28,r 29,.SRLI)⟩,
   ⟨120, .base 0x01ce0e33, .RTYPE (r 28,r 28,r 28,.ADD), .RTYPE (r 28,r 28,r 28,.ADD)⟩,
   ⟨124, .base 0x00630333, .RTYPE (r 6,r 6,r 6,.ADD), .RTYPE (r 6,r 6,r 6,.ADD)⟩,
   ⟨128, .base 0x01d30333, .RTYPE (r 29,r 6,r 6,.ADD), .RTYPE (r 29,r 6,r 6,.ADD)⟩,
   ⟨132, .base 0x00d33eb3, .RTYPE (r 13,r 6,r 29,.SLTU), .RTYPE (r 13,r 6,r 29,.SLTU)⟩,
   ⟨136, .base 0xfffe8e93, .ITYPE (-1,r 29,r 29,.ADDI), .ITYPE (-1,r 29,r 29,.ADDI)⟩,
   ⟨140, .base 0x00defeb3, .RTYPE (r 13,r 29,r 29,.AND), .RTYPE (r 13,r 29,r 29,.AND)⟩,
   ⟨144, .base 0x41d30333, .RTYPE (r 29,r 6,r 6,.SUB), .RTYPE (r 29,r 6,r 6,.SUB)⟩,
   ⟨148, .base 0xfff38393, .ITYPE (-1,r 7,r 7,.ADDI), .ITYPE (-1,r 7,r 7,.ADDI)⟩,
   ⟨152, .base 0xfc039ee3, .BTYPE (-36,r 0,r 7,.BNE), .BTYPE (-36,r 0,r 7,.BNE)⟩,
   ⟨156, .base 0x02d81c63, .BTYPE (56,r 13,r 16,.BNE), .BTYPE (56,r 13,r 16,.BNE)⟩,
   ⟨160, .base 0x00030893, .ITYPE (0,r 6,r 17,.ADDI), .ITYPE (0,r 6,r 17,.ADDI)⟩,
   ⟨164, .base 0x00289393, .SHIFTIOP (2,r 17,r 7,.SLLI), .SHIFTIOP (2,r 17,r 7,.SLLI)⟩,
   ⟨168, .base 0x007503b3, .RTYPE (r 7,r 10,r 7,.ADD), .RTYPE (r 7,r 10,r 7,.ADD)⟩,
   ⟨172, .base 0x0003e283, .LOAD (0,r 7,r 5,true,4), .LOAD (0,r 7,r 5,true,4)⟩,
   ⟨176, .base 0x04028a63, .BTYPE (84,r 0,r 5,.BEQ), .BTYPE (84,r 0,r 5,.BEQ)⟩,
   ⟨180, .base 0xfff28293, .ITYPE (-1,r 5,r 5,.ADDI), .ITYPE (-1,r 5,r 5,.ADDI)⟩,
   ⟨184, .base 0xf4d81ee3, .BTYPE (-164,r 13,r 16,.BNE), .BTYPE (-164,r 13,r 16,.BNE)⟩,
   ⟨188, .base 0x00e29463, .BTYPE (8,r 14,r 5,.BNE), .BTYPE (8,r 14,r 5,.BNE)⟩,
   ⟨192, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨196, .base 0x00188893, .ITYPE (1,r 17,r 17,.ADDI), .ITYPE (1,r 17,r 17,.ADDI)⟩,
   ⟨200, .base 0xfcd8eee3, .BTYPE (-36,r 13,r 17,.BLTU), .BTYPE (-36,r 13,r 17,.BLTU)⟩,
   ⟨204, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨208, .base 0xfd5ff06f, .JAL (-44,r 0), .JAL (-44,r 0)⟩,
   ⟨212, .base 0x0108e863, .BTYPE (16,r 16,r 17,.BLTU), .BTYPE (16,r 16,r 17,.BLTU)⟩,
   ⟨216, .base 0x00687a63, .BTYPE (20,r 6,r 16,.BGEU), .BTYPE (20,r 6,r 16,.BGEU)⟩,
   ⟨220, .base 0x0068e863, .BTYPE (16,r 6,r 17,.BLTU), .BTYPE (16,r 6,r 17,.BLTU)⟩,
   ⟨224, .base 0xfe5ff06f, .JAL (-28,r 0), .JAL (-28,r 0)⟩,
   ⟨228, .base 0xfe6860e3, .BTYPE (-32,r 6,r 16,.BLTU), .BTYPE (-32,r 6,r 16,.BLTU)⟩,
   ⟨232, .base 0xfc68fee3, .BTYPE (-36,r 6,r 17,.BGEU), .BTYPE (-36,r 6,r 17,.BGEU)⟩,
   ⟨236, .base 0x00128293, .ITYPE (1,r 5,r 5,.ADDI), .ITYPE (1,r 5,r 5,.ADDI)⟩,
   ⟨240, .base 0x00281393, .SHIFTIOP (2,r 16,r 7,.SLLI), .SHIFTIOP (2,r 16,r 7,.SLLI)⟩,
   ⟨244, .base 0x007503b3, .RTYPE (r 7,r 10,r 7,.ADD), .RTYPE (r 7,r 10,r 7,.ADD)⟩,
   ⟨248, .base 0x0053a023, .STORE (0,r 5,r 7,4), .STORE (0,r 5,r 7,4)⟩,
   ⟨252, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨256, .base 0xfc5ff06f, .JAL (-60,r 0), .JAL (-60,r 0)⟩,
   ⟨260, .base 0x00d80863, .BTYPE (16,r 13,r 16,.BEQ), .BTYPE (16,r 13,r 16,.BEQ)⟩,
   ⟨264, .base 0x00281393, .SHIFTIOP (2,r 16,r 7,.SLLI), .SHIFTIOP (2,r 16,r 7,.SLLI)⟩,
   ⟨268, .base 0x007503b3, .RTYPE (r 7,r 10,r 7,.ADD), .RTYPE (r 7,r 10,r 7,.ADD)⟩,
   ⟨272, .base 0x0003a023, .STORE (0,r 0,r 7,4), .STORE (0,r 0,r 7,4)⟩,
   ⟨276, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨280, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 284

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 7 => s.regs.get? .x7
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

def siteAt (index : Fin 71) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 71) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 71) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 71) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 71) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.IdxDel.RISCV64
