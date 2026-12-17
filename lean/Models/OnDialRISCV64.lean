import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnDial

noncomputable section

namespace Libp2p.OnDial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfb010113, .ITYPE (4016,r 2,r 2,.ADDI), .ITYPE (4016,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨20, .base 0x0006b703, .LOAD (0,r 13,r 14,false,8), .LOAD (0,r 13,r 14,false,8)⟩,
   ⟨24, .base 0x0705b783, .LOAD (112,r 11,r 15,false,8), .LOAD (112,r 11,r 15,false,8)⟩,
   ⟨28, .base 0x00a79793, .SHIFTIOP (10,r 15,r 15,.SLLI), .SHIFTIOP (10,r 15,r 15,.SLLI)⟩,
   ⟨32, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨36, .base 0x02f13423, .STORE (40,r 15,r 2,8), .STORE (40,r 15,r 2,8)⟩,
   ⟨40, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨44, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨48, .base 0x03810613, .ITYPE (56,r 2,r 12,.ADDI), .ITYPE (56,r 2,r 12,.ADDI)⟩,
   ⟨52, .base 0x24d0d0ef, .JAL (55884,r 1), .JAL (55884,r 1)⟩,
   ⟨56, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨60, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨64, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨68, .base 0x03813683, .LOAD (56,r 2,r 13,false,8), .LOAD (56,r 2,r 13,false,8)⟩,
   ⟨72, .base 0x01063703, .LOAD (16,r 12,r 14,false,8), .LOAD (16,r 12,r 14,false,8)⟩,
   ⟨76, .base 0x01870793, .ITYPE (24,r 14,r 15,.ADDI), .ITYPE (24,r 14,r 15,.ADDI)⟩,
   ⟨80, .base 0x00063803, .LOAD (0,r 12,r 16,false,8), .LOAD (0,r 12,r 16,false,8)⟩,
   ⟨84, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨88, .base 0x00f607b3, .RTYPE (r 15,r 12,r 15,.ADD), .RTYPE (r 15,r 12,r 15,.ADD)⟩,
   ⟨92, .base 0x0105b883, .LOAD (16,r 11,r 17,false,8), .LOAD (16,r 11,r 17,false,8)⟩,
   ⟨96, .base 0x02069863, .BTYPE (48,r 0,r 13,.BNE), .BTYPE (48,r 0,r 13,.BNE)⟩,
   ⟨100, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨104, .base 0x10586863, .BTYPE (272,r 5,r 16,.BLTU), .BTYPE (272,r 5,r 16,.BLTU)⟩,
   ⟨108, .base 0x00900313, .ITYPE (9,r 0,r 6,.ADDI), .ITYPE (9,r 0,r 6,.ADDI)⟩,
   ⟨112, .base 0x0057b023, .STORE (0,r 5,r 15,8), .STORE (0,r 5,r 15,8)⟩,
   ⟨116, .base 0x0067b423, .STORE (8,r 6,r 15,8), .STORE (8,r 6,r 15,8)⟩,
   ⟨120, .base 0x0117b823, .STORE (16,r 17,r 15,8), .STORE (16,r 17,r 15,8)⟩,
   ⟨124, .base 0x00400393, .ITYPE (4,r 0,r 7,.ADDI), .ITYPE (4,r 0,r 7,.ADDI)⟩,
   ⟨128, .base 0x0077bc23, .STORE (24,r 7,r 15,8), .STORE (24,r 7,r 15,8)⟩,
   ⟨132, .base 0x02070713, .ITYPE (32,r 14,r 14,.ADDI), .ITYPE (32,r 14,r 14,.ADDI)⟩,
   ⟨136, .base 0x00e63823, .STORE (16,r 14,r 12,8), .STORE (16,r 14,r 12,8)⟩,
   ⟨140, .base 0x0ec0006f, .JAL (236,r 0), .JAL (236,r 0)⟩,
   ⟨144, .base 0x00d502b3, .RTYPE (r 13,r 10,r 5,.ADD), .RTYPE (r 13,r 10,r 5,.ADD)⟩,
   ⟨148, .base 0x0112bc23, .STORE (24,r 17,r 5,8), .STORE (24,r 17,r 5,8)⟩,
   ⟨152, .base 0x0185b303, .LOAD (24,r 11,r 6,false,8), .LOAD (24,r 11,r 6,false,8)⟩,
   ⟨156, .base 0x0262b023, .STORE (32,r 6,r 5,8), .STORE (32,r 6,r 5,8)⟩,
   ⟨160, .base 0x0205b303, .LOAD (32,r 11,r 6,false,8), .LOAD (32,r 11,r 6,false,8)⟩,
   ⟨164, .base 0x0262b423, .STORE (40,r 6,r 5,8), .STORE (40,r 6,r 5,8)⟩,
   ⟨168, .base 0x0285b303, .LOAD (40,r 11,r 6,false,8), .LOAD (40,r 11,r 6,false,8)⟩,
   ⟨172, .base 0x0262b823, .STORE (48,r 6,r 5,8), .STORE (48,r 6,r 5,8)⟩,
   ⟨176, .base 0x0305b303, .LOAD (48,r 11,r 6,false,8), .LOAD (48,r 11,r 6,false,8)⟩,
   ⟨180, .base 0x0262bc23, .STORE (56,r 6,r 5,8), .STORE (56,r 6,r 5,8)⟩,
   ⟨184, .base 0x0385b883, .LOAD (56,r 11,r 17,false,8), .LOAD (56,r 11,r 17,false,8)⟩,
   ⟨188, .base 0x0512b423, .STORE (72,r 17,r 5,8), .STORE (72,r 17,r 5,8)⟩,
   ⟨192, .base 0x00088e63, .BTYPE (28,r 0,r 17,.BEQ), .BTYPE (28,r 0,r 17,.BEQ)⟩,
   ⟨196, .base 0xfff88893, .ITYPE (4095,r 17,r 17,.ADDI), .ITYPE (4095,r 17,r 17,.ADDI)⟩,
   ⟨200, .base 0x011583b3, .RTYPE (r 17,r 11,r 7,.ADD), .RTYPE (r 17,r 11,r 7,.ADD)⟩,
   ⟨204, .base 0x0403c303, .LOAD (64,r 7,r 6,true,1), .LOAD (64,r 7,r 6,true,1)⟩,
   ⟨208, .base 0x011283b3, .RTYPE (r 17,r 5,r 7,.ADD), .RTYPE (r 17,r 5,r 7,.ADD)⟩,
   ⟨212, .base 0x04638823, .STORE (80,r 6,r 7,1), .STORE (80,r 6,r 7,1)⟩,
   ⟨216, .base 0xfe9ff06f, .JAL (2097128,r 0), .JAL (2097128,r 0)⟩,
   ⟨220, .base 0x0705b303, .LOAD (112,r 11,r 6,false,8), .LOAD (112,r 11,r 6,false,8)⟩,
   ⟨224, .base 0x00030e63, .BTYPE (28,r 0,r 6,.BEQ), .BTYPE (28,r 0,r 6,.BEQ)⟩,
   ⟨228, .base 0x000013b7, .UTYPE (1,r 7,.LUI), .UTYPE (1,r 7,.LUI)⟩,
   ⟨232, .base 0xc0138393, .ITYPE (3073,r 7,r 7,.ADDI), .ITYPE (3073,r 7,r 7,.ADDI)⟩,
   ⟨236, .base 0x0072b423, .STORE (8,r 7,r 5,8), .STORE (8,r 7,r 5,8)⟩,
   ⟨240, .base 0x0785b383, .LOAD (120,r 11,r 7,false,8), .LOAD (120,r 11,r 7,false,8)⟩,
   ⟨244, .base 0x6872b423, .STORE (1672,r 7,r 5,8), .STORE (1672,r 7,r 5,8)⟩,
   ⟨248, .base 0x0800006f, .JAL (128,r 0), .JAL (128,r 0)⟩,
   ⟨252, .base 0x0002b303, .LOAD (0,r 5,r 6,false,8), .LOAD (0,r 5,r 6,false,8)⟩,
   ⟨256, .base 0x03800293, .ITYPE (56,r 0,r 5,.ADDI), .ITYPE (56,r 0,r 5,.ADDI)⟩,
   ⟨260, .base 0x06586663, .BTYPE (108,r 5,r 16,.BLTU), .BTYPE (108,r 5,r 16,.BLTU)⟩,
   ⟨264, .base 0x51053383, .LOAD (1296,r 10,r 7,false,8), .LOAD (1296,r 10,r 7,false,8)⟩,
   ⟨268, .base 0x407686b3, .RTYPE (r 7,r 13,r 13,.SUB), .RTYPE (r 7,r 13,r 13,.SUB)⟩,
   ⟨272, .base 0x000d93b7, .UTYPE (217,r 7,.LUI), .UTYPE (217,r 7,.LUI)⟩,
   ⟨276, .base 0xfd938393, .ITYPE (4057,r 7,r 7,.ADDI), .ITYPE (4057,r 7,r 7,.ADDI)⟩,
   ⟨280, .base 0x00d39393, .SHIFTIOP (13,r 7,r 7,.SLLI), .SHIFTIOP (13,r 7,r 7,.SLLI)⟩,
   ⟨284, .base 0xfb238393, .ITYPE (4018,r 7,r 7,.ADDI), .ITYPE (4018,r 7,r 7,.ADDI)⟩,
   ⟨288, .base 0x027686b3, .MUL (r 7,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 7,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨292, .base 0x01b69693, .SHIFTIOP (27,r 13,r 13,.SLLI), .SHIFTIOP (27,r 13,r 13,.SLLI)⟩,
   ⟨296, .base 0x0206d693, .SHIFTIOP (32,r 13,r 13,.SRLI), .SHIFTIOP (32,r 13,r 13,.SRLI)⟩,
   ⟨300, .base 0x02031313, .SHIFTIOP (32,r 6,r 6,.SLLI), .SHIFTIOP (32,r 6,r 6,.SLLI)⟩,
   ⟨304, .base 0x0066e6b3, .RTYPE (r 6,r 13,r 13,.OR), .RTYPE (r 6,r 13,r 13,.OR)⟩,
   ⟨308, .base 0x00100313, .ITYPE (1,r 0,r 6,.ADDI), .ITYPE (1,r 0,r 6,.ADDI)⟩,
   ⟨312, .base 0x0057b023, .STORE (0,r 5,r 15,8), .STORE (0,r 5,r 15,8)⟩,
   ⟨316, .base 0x0067b423, .STORE (8,r 6,r 15,8), .STORE (8,r 6,r 15,8)⟩,
   ⟨320, .base 0x00d7b823, .STORE (16,r 13,r 15,8), .STORE (16,r 13,r 15,8)⟩,
   ⟨324, .base 0x0185b303, .LOAD (24,r 11,r 6,false,8), .LOAD (24,r 11,r 6,false,8)⟩,
   ⟨328, .base 0x0067bc23, .STORE (24,r 6,r 15,8), .STORE (24,r 6,r 15,8)⟩,
   ⟨332, .base 0x0205b303, .LOAD (32,r 11,r 6,false,8), .LOAD (32,r 11,r 6,false,8)⟩,
   ⟨336, .base 0x0267b023, .STORE (32,r 6,r 15,8), .STORE (32,r 6,r 15,8)⟩,
   ⟨340, .base 0x0285b303, .LOAD (40,r 11,r 6,false,8), .LOAD (40,r 11,r 6,false,8)⟩,
   ⟨344, .base 0x0267b423, .STORE (40,r 6,r 15,8), .STORE (40,r 6,r 15,8)⟩,
   ⟨348, .base 0x0305b303, .LOAD (48,r 11,r 6,false,8), .LOAD (48,r 11,r 6,false,8)⟩,
   ⟨352, .base 0x0267b823, .STORE (48,r 6,r 15,8), .STORE (48,r 6,r 15,8)⟩,
   ⟨356, .base 0x03870713, .ITYPE (56,r 14,r 14,.ADDI), .ITYPE (56,r 14,r 14,.ADDI)⟩,
   ⟨360, .base 0x00e63823, .STORE (16,r 14,r 12,8), .STORE (16,r 14,r 12,8)⟩,
   ⟨364, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨368, .base 0x03810593, .ITYPE (56,r 2,r 11,.ADDI), .ITYPE (56,r 2,r 11,.ADDI)⟩,
   ⟨372, .base 0xb3dff0ef, .JAL (2095932,r 1), .JAL (2095932,r 1)⟩,
   ⟨376, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨380, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨384, .base 0x05010113, .ITYPE (80,r 2,r 2,.ADDI), .ITYPE (80,r 2,r 2,.ADDI)⟩,
   ⟨388, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 392

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 14 => s.regs.get? .x14
  | .Regidx 15 => s.regs.get? .x15
  | .Regidx 16 => s.regs.get? .x16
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

def siteAt (index : Fin 98) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 98) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 98) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 98) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 98) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.OnDial.RISCV64
