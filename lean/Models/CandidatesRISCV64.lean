import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.Candidates

noncomputable section

namespace Libp2p.Candidates.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨4, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨8, .base 0x00063803, .LOAD (0,r 12,r 16,false,8), .LOAD (0,r 12,r 16,false,8)⟩,
   ⟨12, .base 0x13077463, .BTYPE (296,r 16,r 14,.BGEU), .BTYPE (296,r 16,r 14,.BGEU)⟩,
   ⟨16, .base 0x00456803, .LOAD (4,r 10,r 16,true,4), .LOAD (4,r 10,r 16,true,4)⟩,
   ⟨20, .base 0x00100313, .ITYPE (1,r 0,r 6,.ADDI), .ITYPE (1,r 0,r 6,.ADDI)⟩,
   ⟨24, .base 0x10681463, .BTYPE (264,r 6,r 16,.BNE), .BTYPE (264,r 6,r 16,.BNE)⟩,
   ⟨28, .base 0x04853803, .LOAD (72,r 10,r 16,false,8), .LOAD (72,r 10,r 16,false,8)⟩,
   ⟨32, .base 0x00287893, .ITYPE (2,r 16,r 17,.ANDI), .ITYPE (2,r 16,r 17,.ANDI)⟩,
   ⟨36, .base 0x0e088e63, .BTYPE (252,r 0,r 17,.BEQ), .BTYPE (252,r 0,r 17,.BEQ)⟩,
   ⟨40, .base 0x05053883, .LOAD (80,r 10,r 17,false,8), .LOAD (80,r 10,r 17,false,8)⟩,
   ⟨44, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨48, .base 0x0e688863, .BTYPE (240,r 6,r 17,.BEQ), .BTYPE (240,r 6,r 17,.BEQ)⟩,
   ⟨52, .base 0x01063883, .LOAD (16,r 12,r 17,false,8), .LOAD (16,r 12,r 17,false,8)⟩,
   ⟨56, .base 0x2008f893, .ITYPE (512,r 17,r 17,.ANDI), .ITYPE (512,r 17,r 17,.ANDI)⟩,
   ⟨60, .base 0x00088663, .BTYPE (12,r 0,r 17,.BEQ), .BTYPE (12,r 0,r 17,.BEQ)⟩,
   ⟨64, .base 0x00187813, .ITYPE (1,r 16,r 16,.ANDI), .ITYPE (1,r 16,r 16,.ANDI)⟩,
   ⟨68, .base 0x0c080e63, .BTYPE (220,r 0,r 16,.BEQ), .BTYPE (220,r 0,r 16,.BEQ)⟩,
   ⟨72, .base 0x0005b803, .LOAD (0,r 11,r 16,false,8), .LOAD (0,r 11,r 16,false,8)⟩,
   ⟨76, .base 0x01063883, .LOAD (16,r 12,r 17,false,8), .LOAD (16,r 12,r 17,false,8)⟩,
   ⟨80, .base 0x0018e893, .ITYPE (1,r 17,r 17,.ORI), .ITYPE (1,r 17,r 17,.ORI)⟩,
   ⟨84, .base 0x0ff8f893, .ITYPE (255,r 17,r 17,.ANDI), .ITYPE (255,r 17,r 17,.ANDI)⟩,
   ⟨88, .base 0x01187333, .RTYPE (r 17,r 16,r 6,.AND), .RTYPE (r 17,r 16,r 6,.AND)⟩,
   ⟨92, .base 0x0d131263, .BTYPE (196,r 17,r 6,.BNE), .BTYPE (196,r 17,r 6,.BNE)⟩,
   ⟨96, .base 0x01863883, .LOAD (24,r 12,r 17,false,8), .LOAD (24,r 12,r 17,false,8)⟩,
   ⟨100, .base 0x0ff8f313, .ITYPE (255,r 17,r 6,.ANDI), .ITYPE (255,r 17,r 6,.ANDI)⟩,
   ⟨104, .base 0x00687333, .RTYPE (r 6,r 16,r 6,.AND), .RTYPE (r 6,r 16,r 6,.AND)⟩,
   ⟨108, .base 0x0a031a63, .BTYPE (180,r 0,r 6,.BNE), .BTYPE (180,r 0,r 6,.BNE)⟩,
   ⟨112, .base 0x1008f893, .ITYPE (256,r 17,r 17,.ANDI), .ITYPE (256,r 17,r 17,.ANDI)⟩,
   ⟨116, .base 0x00088863, .BTYPE (16,r 0,r 17,.BEQ), .BTYPE (16,r 0,r 17,.BEQ)⟩,
   ⟨120, .base 0x0105b803, .LOAD (16,r 11,r 16,false,8), .LOAD (16,r 11,r 16,false,8)⟩,
   ⟨124, .base 0x02863883, .LOAD (40,r 12,r 17,false,8), .LOAD (40,r 12,r 17,false,8)⟩,
   ⟨128, .base 0x0b08e063, .BTYPE (160,r 16,r 17,.BLTU), .BTYPE (160,r 16,r 17,.BLTU)⟩,
   ⟨132, .base 0x0a053803, .LOAD (160,r 10,r 16,false,8), .LOAD (160,r 10,r 16,false,8)⟩,
   ⟨136, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨140, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨144, .base 0x00686c63, .BTYPE (24,r 6,r 16,.BLTU), .BTYPE (24,r 6,r 16,.BLTU)⟩,
   ⟨148, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨152, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨156, .base 0x03036463, .BTYPE (40,r 16,r 6,.BLTU), .BTYPE (40,r 16,r 6,.BLTU)⟩,
   ⟨160, .base 0x41000833, .RTYPE (r 16,r 0,r 16,.SUB), .RTYPE (r 16,r 0,r 16,.SUB)⟩,
   ⟨164, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨168, .base 0x7ff00313, .ITYPE (2047,r 0,r 6,.ADDI), .ITYPE (2047,r 0,r 6,.ADDI)⟩,
   ⟨172, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨176, .base 0x01036a63, .BTYPE (20,r 16,r 6,.BLTU), .BTYPE (20,r 16,r 6,.BLTU)⟩,
   ⟨180, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨184, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨188, .base 0x00680833, .RTYPE (r 6,r 16,r 16,.ADD), .RTYPE (r 6,r 16,r 16,.ADD)⟩,
   ⟨192, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨196, .base 0xfff00813, .ITYPE (4095,r 0,r 16,.ADDI), .ITYPE (4095,r 0,r 16,.ADDI)⟩,
   ⟨200, .base 0x02063883, .LOAD (32,r 12,r 17,false,8), .LOAD (32,r 12,r 17,false,8)⟩,
   ⟨204, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨208, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨212, .base 0x0068ec63, .BTYPE (24,r 6,r 17,.BLTU), .BTYPE (24,r 6,r 17,.BLTU)⟩,
   ⟨216, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨220, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨224, .base 0x03136463, .BTYPE (40,r 17,r 6,.BLTU), .BTYPE (40,r 17,r 6,.BLTU)⟩,
   ⟨228, .base 0x411008b3, .RTYPE (r 17,r 0,r 17,.SUB), .RTYPE (r 17,r 0,r 17,.SUB)⟩,
   ⟨232, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨236, .base 0x7ff00313, .ITYPE (2047,r 0,r 6,.ADDI), .ITYPE (2047,r 0,r 6,.ADDI)⟩,
   ⟨240, .base 0x03431313, .SHIFTIOP (52,r 6,r 6,.SLLI), .SHIFTIOP (52,r 6,r 6,.SLLI)⟩,
   ⟨244, .base 0x01136a63, .BTYPE (20,r 17,r 6,.BLTU), .BTYPE (20,r 17,r 6,.BLTU)⟩,
   ⟨248, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨252, .base 0x03f31313, .SHIFTIOP (63,r 6,r 6,.SLLI), .SHIFTIOP (63,r 6,r 6,.SLLI)⟩,
   ⟨256, .base 0x006888b3, .RTYPE (r 6,r 17,r 17,.ADD), .RTYPE (r 6,r 17,r 17,.ADD)⟩,
   ⟨260, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨264, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨268, .base 0x01186a63, .BTYPE (20,r 17,r 16,.BLTU), .BTYPE (20,r 17,r 16,.BLTU)⟩,
   ⟨272, .base 0x00279313, .SHIFTIOP (2,r 15,r 6,.SLLI), .SHIFTIOP (2,r 15,r 6,.SLLI)⟩,
   ⟨276, .base 0x00668333, .RTYPE (r 6,r 13,r 6,.ADD), .RTYPE (r 6,r 13,r 6,.ADD)⟩,
   ⟨280, .base 0x00e32023, .STORE (0,r 14,r 6,4), .STORE (0,r 14,r 6,4)⟩,
   ⟨284, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨288, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨292, .base 0x0b850513, .ITYPE (184,r 10,r 10,.ADDI), .ITYPE (184,r 10,r 10,.ADDI)⟩,
   ⟨296, .base 0x00863803, .LOAD (8,r 12,r 16,false,8), .LOAD (8,r 12,r 16,false,8)⟩,
   ⟨300, .base 0x010585b3, .RTYPE (r 16,r 11,r 11,.ADD), .RTYPE (r 16,r 11,r 11,.ADD)⟩,
   ⟨304, .base 0xed9ff06f, .JAL (2096856,r 0), .JAL (2096856,r 0)⟩,
   ⟨308, .base 0x00f63023, .STORE (0,r 15,r 12,8), .STORE (0,r 15,r 12,8)⟩,
   ⟨312, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨316, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 320

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 6 => s.regs.get? .x6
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

def siteAt (index : Fin 80) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 80) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 80) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 80) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 80) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.Candidates.RISCV64
