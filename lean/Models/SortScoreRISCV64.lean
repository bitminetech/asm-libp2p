import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.SortScore

noncomputable section

namespace Libp2p.SortScore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0005b583, .LOAD (0,r 11,r 11,false,8), .LOAD (0,r 11,r 11,false,8)⟩,
   ⟨4, .base 0x00100693, .ITYPE (1,r 0,r 13,.ADDI), .ITYPE (1,r 0,r 13,.ADDI)⟩,
   ⟨8, .base 0x0eb6fc63, .BTYPE (248,r 11,r 13,.BGEU), .BTYPE (248,r 11,r 13,.BGEU)⟩,
   ⟨12, .base 0x00269293, .SHIFTIOP (2,r 13,r 5,.SLLI), .SHIFTIOP (2,r 13,r 5,.SLLI)⟩,
   ⟨16, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨20, .base 0x0002e783, .LOAD (0,r 5,r 15,true,4), .LOAD (0,r 5,r 15,true,4)⟩,
   ⟨24, .base 0x0b800313, .ITYPE (184,r 0,r 6,.ADDI), .ITYPE (184,r 0,r 6,.ADDI)⟩,
   ⟨28, .base 0x02678833, .MUL (r 6,r 15,r 16,⟨.Low,.Signed,.Signed⟩), .MUL (r 6,r 15,r 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨32, .base 0x00c80833, .RTYPE (r 12,r 16,r 16,.ADD), .RTYPE (r 12,r 16,r 16,.ADD)⟩,
   ⟨36, .base 0x0a083803, .LOAD (160,r 16,r 16,false,8), .LOAD (160,r 16,r 16,false,8)⟩,
   ⟨40, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨44, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨48, .base 0x00686c63, .BTYPE (24,r 6,r 16,.BLTU), .BTYPE (24,r 6,r 16,.BLTU)⟩,
   ⟨52, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨56, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨60, .base 0x03036463, .BTYPE (40,r 16,r 6,.BLTU), .BTYPE (40,r 16,r 6,.BLTU)⟩,
   ⟨64, .base 0x41000833, .RTYPE (r 16,r 0,r 16,.SUB), .RTYPE (r 16,r 0,r 16,.SUB)⟩,
   ⟨68, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨72, .base 0x7ff00313, .ITYPE (2047,r 0,r 6,.ADDI), .ITYPE (2047,r 0,r 6,.ADDI)⟩,
   ⟨76, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨80, .base 0x01036a63, .BTYPE (20,r 16,r 6,.BLTU), .BTYPE (20,r 16,r 6,.BLTU)⟩,
   ⟨84, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨88, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨92, .base 0x00680833, .RTYPE (r 6,r 16,r 16,.ADD), .RTYPE (r 6,r 16,r 16,.ADD)⟩,
   ⟨96, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨100, .base 0xfff00813, .ITYPE (4095,r 0,r 16,.ADDI), .ITYPE (4095,r 0,r 16,.ADDI)⟩,
   ⟨104, .base 0x00068713, .ITYPE (0,r 13,r 14,.ADDI), .ITYPE (0,r 13,r 14,.ADDI)⟩,
   ⟨108, .base 0x08070063, .BTYPE (128,r 0,r 14,.BEQ), .BTYPE (128,r 0,r 14,.BEQ)⟩,
   ⟨112, .base 0xfff70393, .ITYPE (4095,r 14,r 7,.ADDI), .ITYPE (4095,r 14,r 7,.ADDI)⟩,
   ⟨116, .base 0x00239293, .SHIFTIOP (2,r 7,r 5,.SLLI), .SHIFTIOP (2,r 7,r 5,.SLLI)⟩,
   ⟨120, .base 0x005502b3, .RTYPE (r 5,r 10,r 5,.ADD), .RTYPE (r 5,r 10,r 5,.ADD)⟩,
   ⟨124, .base 0x0002e883, .LOAD (0,r 5,r 17,true,4), .LOAD (0,r 5,r 17,true,4)⟩,
   ⟨128, .base 0x0b800313, .ITYPE (184,r 0,r 6,.ADDI), .ITYPE (184,r 0,r 6,.ADDI)⟩,
   ⟨132, .base 0x026888b3, .MUL (r 6,r 17,r 17,⟨.Low,.Signed,.Signed⟩), .MUL (r 6,r 17,r 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨136, .base 0x00c888b3, .RTYPE (r 12,r 17,r 17,.ADD), .RTYPE (r 12,r 17,r 17,.ADD)⟩,
   ⟨140, .base 0x0a08b883, .LOAD (160,r 17,r 17,false,8), .LOAD (160,r 17,r 17,false,8)⟩,
   ⟨144, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨148, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨152, .base 0x0068ec63, .BTYPE (24,r 6,r 17,.BLTU), .BTYPE (24,r 6,r 17,.BLTU)⟩,
   ⟨156, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨160, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨164, .base 0x03136463, .BTYPE (40,r 17,r 6,.BLTU), .BTYPE (40,r 17,r 6,.BLTU)⟩,
   ⟨168, .base 0x411008b3, .RTYPE (r 17,r 0,r 17,.SUB), .RTYPE (r 17,r 0,r 17,.SUB)⟩,
   ⟨172, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨176, .base 0x7ff00313, .ITYPE (2047,r 0,r 6,.ADDI), .ITYPE (2047,r 0,r 6,.ADDI)⟩,
   ⟨180, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨184, .base 0x01136a63, .BTYPE (20,r 17,r 6,.BLTU), .BTYPE (20,r 17,r 6,.BLTU)⟩,
   ⟨188, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨192, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨196, .base 0x006888b3, .RTYPE (r 6,r 17,r 17,.ADD), .RTYPE (r 6,r 17,r 17,.ADD)⟩,
   ⟨200, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨204, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨208, .base 0x0108fe63, .BTYPE (28,r 16,r 17,.BGEU), .BTYPE (28,r 16,r 17,.BGEU)⟩,
   ⟨212, .base 0x0002ee03, .LOAD (0,r 5,r 28,true,4), .LOAD (0,r 5,r 28,true,4)⟩,
   ⟨216, .base 0x00271e93, .SHIFTIOP (2,r 14,r 29,.SLLI), .SHIFTIOP (2,r 14,r 29,.SLLI)⟩,
   ⟨220, .base 0x01d50eb3, .RTYPE (r 29,r 10,r 29,.ADD), .RTYPE (r 29,r 10,r 29,.ADD)⟩,
   ⟨224, .base 0x01cea023, .STORE (0,r 28,r 29,4), .STORE (0,r 28,r 29,4)⟩,
   ⟨228, .base 0x00038713, .ITYPE (0,r 7,r 14,.ADDI), .ITYPE (0,r 7,r 14,.ADDI)⟩,
   ⟨232, .base 0xf85ff06f, .JAL (2097028,r 0), .JAL (2097028,r 0)⟩,
   ⟨236, .base 0x00271e93, .SHIFTIOP (2,r 14,r 29,.SLLI), .SHIFTIOP (2,r 14,r 29,.SLLI)⟩,
   ⟨240, .base 0x01d50eb3, .RTYPE (r 29,r 10,r 29,.ADD), .RTYPE (r 29,r 10,r 29,.ADD)⟩,
   ⟨244, .base 0x00fea023, .STORE (0,r 15,r 29,4), .STORE (0,r 15,r 29,4)⟩,
   ⟨248, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨252, .base 0xf0dff06f, .JAL (2096908,r 0), .JAL (2096908,r 0)⟩,
   ⟨256, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨260, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 264

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 17 => s.regs.get? .x17
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 29 => s.regs.get? .x29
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

def siteAt (index : Fin 66) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 66) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 66) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 66) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 66) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.SortScore.RISCV64
