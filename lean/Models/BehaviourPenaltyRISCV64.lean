import Models.YamuxHeaderRISCV64
import Models.RISCV64LinuxRAM
import Models.RISCV64FFlags

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open YamuxHeader.RISCV64 (encodingAt)

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding

def image : List (BitVec 8) :=
  [0x8c, 0x61, 0x14, 0x61, 0x01, 0x46, 0x13, 0x97, 0x16, 0x00, 0x05, 0x83,
   0x93, 0x57, 0x47, 0x03, 0x93, 0x02, 0xf0, 0x7f, 0x63, 0x87, 0x57, 0x00,
   0x95, 0xe5, 0x63, 0x19, 0x07, 0x12, 0x81, 0x46, 0x35, 0xa2, 0x93, 0x12,
   0xc7, 0x00, 0x63, 0x8b, 0x02, 0x00, 0x93, 0xd2, 0xf2, 0x03, 0x63, 0x94,
   0x02, 0x00, 0x13, 0x66, 0x06, 0x01, 0xb7, 0xf6, 0xff, 0x00, 0x9e, 0x16,
   0x63, 0x88, 0x05, 0x10, 0x85, 0x4f, 0x11, 0xa0, 0x81, 0x4f, 0x13, 0x08,
   0xe0, 0x43, 0x63, 0xc5, 0x05, 0x00, 0x86, 0x05, 0x7d, 0x18, 0xe5, 0xbf,
   0x93, 0xd8, 0xb5, 0x00, 0x93, 0xf2, 0xf5, 0x7f, 0x33, 0x33, 0x50, 0x00,
   0x33, 0x66, 0x66, 0x00, 0x13, 0xf3, 0x18, 0x00, 0x93, 0x82, 0xf2, 0x3f,
   0x9a, 0x92, 0x93, 0xd2, 0xb2, 0x00, 0x96, 0x98, 0x93, 0xd2, 0x58, 0x03,
   0x63, 0x85, 0x02, 0x00, 0x93, 0xd8, 0x18, 0x00, 0x05, 0x08, 0x63, 0x95,
   0x0f, 0x0c, 0x93, 0xd3, 0xf6, 0x03, 0x13, 0x13, 0xc7, 0x00, 0x13, 0x53,
   0xc3, 0x00, 0x91, 0xc7, 0x85, 0x42, 0xd2, 0x12, 0x33, 0x63, 0x53, 0x00,
   0x11, 0xa0, 0x85, 0x47, 0x1e, 0x8e, 0x63, 0x6d, 0xf8, 0x00, 0x63, 0xe4,
   0x07, 0x01, 0x63, 0x79, 0x13, 0x01, 0xbe, 0x82, 0xc2, 0x87, 0x16, 0x88,
   0x9a, 0x82, 0x46, 0x83, 0x96, 0x88, 0x01, 0x4e, 0x0e, 0x03, 0x8e, 0x08,
   0xb3, 0x82, 0x07, 0x41, 0x63, 0x83, 0x02, 0x02, 0x93, 0x0e, 0x00, 0x04,
   0x63, 0xfd, 0xd2, 0x01, 0xb3, 0x8e, 0x5e, 0x40, 0xb3, 0x9e, 0xd8, 0x01,
   0xb3, 0x3e, 0xd0, 0x01, 0xb3, 0xd8, 0x58, 0x00, 0xb3, 0xe8, 0xd8, 0x01,
   0x19, 0xa0, 0xb3, 0x38, 0x10, 0x01, 0x63, 0x9f, 0x03, 0x00, 0x46, 0x93,
   0x93, 0x52, 0x83, 0x03, 0x63, 0x87, 0x02, 0x02, 0x93, 0x72, 0x13, 0x00,
   0x13, 0x53, 0x13, 0x00, 0x33, 0x63, 0x53, 0x00, 0x85, 0x07, 0x31, 0xa8,
   0x33, 0x03, 0x13, 0x41, 0x63, 0x09, 0x03, 0x00, 0x93, 0x52, 0x73, 0x03,
   0x63, 0x97, 0x02, 0x00, 0x06, 0x03, 0xfd, 0x17, 0xd5, 0xbf, 0x81, 0x46,
   0x35, 0xa0, 0x93, 0x72, 0x73, 0x00, 0xb3, 0x32, 0x50, 0x00, 0x33, 0x66,
   0x56, 0x00, 0x93, 0x52, 0x33, 0x00, 0x93, 0xf2, 0x12, 0x00, 0x0d, 0x03,
   0x16, 0x93, 0x13, 0x53, 0x33, 0x00, 0xfd, 0x17, 0xd2, 0x17, 0xb3, 0x86,
   0x67, 0x00, 0x7e, 0x1e, 0xb3, 0xe6, 0xc6, 0x01, 0x73, 0x20, 0x16, 0x00,
   0x14, 0xe1, 0x01, 0x45, 0x82, 0x80]

/-- The aligned return fetch can read a halfword after the last instruction. -/
def executableExtent : Nat := 344

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def layoutFrom (offset : Nat) : Nat → List (Nat × Encoding)
  | 0 => []
  | fuel + 1 =>
    match encodingAt image offset with
    | none => []
    | some encoded => (offset, encoded) :: layoutFrom (offset + encoded.width) fuel

def layout : List (Nat × Encoding) := layoutFrom 0 172

theorem imagePartition : layout.flatMap (fun site => site.2.bytes) = image := by decide +kernel

theorem layoutSize : layout.length = 110 := by decide +kernel

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites0 : List (Nat × Encoding × instruction) :=
  [(0, .compressed 0x618c, .C_LD (0, c 3, c 3)),
   (2, .compressed 0x6114, .C_LD (0, c 2, c 5)),
   (4, .compressed 0x4601, .C_LI (0x0, r 12)),
   (6, .base 0x00169713, .SHIFTIOP (1, r 13, r 14, .SLLI)),
   (10, .compressed 0x8305, .C_SRLI (1, c 6)),
   (12, .base 0x03475793, .SHIFTIOP (52, r 14, r 15, .SRLI)),
   (16, .base 0x7ff00293, .ITYPE (0x7ff, r 0, r 5, .ADDI)),
   (20, .base 0x00578763, .BTYPE (0xe, r 5, r 15, .BEQ)),
   (24, .compressed 0xe595, .C_BNEZ (0x16, c 3)),
   (26, .base 0x12071963, .BTYPE (0x132, r 0, r 14, .BNE)),
   (30, .compressed 0x4681, .C_LI (0x0, r 13)),
   (32, .compressed 0xa235, .C_J 0x96)]

def sites1 : List (Nat × Encoding × instruction) :=
  [(34, .base 0x00c71293, .SHIFTIOP (12, r 14, r 5, .SLLI)),
   (38, .base 0x00028b63, .BTYPE (0x16, r 0, r 5, .BEQ)),
   (42, .base 0x03f2d293, .SHIFTIOP (63, r 5, r 5, .SRLI)),
   (46, .base 0x00029463, .BTYPE (0x8, r 0, r 5, .BNE)),
   (50, .base 0x01066613, .ITYPE (0x10, r 12, r 12, .ORI)),
   (54, .base 0x00fff6b7, .UTYPE (0xfff, r 13, .LUI)),
   (58, .compressed 0x169e, .C_SLLI (39, r 13)),
   (60, .base 0x10058863, .BTYPE (0x110, r 0, r 11, .BEQ)),
   (64, .compressed 0x4f85, .C_LI (0x1, r 31)),
   (66, .compressed 0xa011, .C_J 0x2),
   (68, .compressed 0x4f81, .C_LI (0x0, r 31)),
   (70, .base 0x43e00813, .ITYPE (0x43e, r 0, r 16, .ADDI))]

def sites2 : List (Nat × Encoding × instruction) :=
  [(74, .base 0x0005c563, .BTYPE (0xa, r 0, r 11, .BLT)),
   (78, .compressed 0x0586, .C_SLLI (1, r 11)),
   (80, .compressed 0x187d, .C_ADDI (0x3f, r 16)),
   (82, .compressed 0xbfe5, .C_J 0x7fc),
   (84, .base 0x00b5d893, .SHIFTIOP (11, r 11, r 17, .SRLI)),
   (88, .base 0x7ff5f293, .ITYPE (0x7ff, r 11, r 5, .ANDI)),
   (92, .base 0x00503333, .RTYPE (r 5, r 0, r 6, .SLTU)),
   (96, .base 0x00666633, .RTYPE (r 6, r 12, r 12, .OR)),
   (100, .base 0x0018f313, .ITYPE (0x1, r 17, r 6, .ANDI)),
   (104, .base 0x3ff28293, .ITYPE (0x3ff, r 5, r 5, .ADDI)),
   (108, .compressed 0x929a, .C_ADD (r 5, r 6)),
   (110, .base 0x00b2d293, .SHIFTIOP (11, r 5, r 5, .SRLI))]

def sites3 : List (Nat × Encoding × instruction) :=
  [(114, .compressed 0x9896, .C_ADD (r 17, r 5)),
   (116, .base 0x0358d293, .SHIFTIOP (53, r 17, r 5, .SRLI)),
   (120, .base 0x00028563, .BTYPE (0xa, r 0, r 5, .BEQ)),
   (124, .base 0x0018d893, .SHIFTIOP (1, r 17, r 17, .SRLI)),
   (128, .compressed 0x0805, .C_ADDI (0x1, r 16)),
   (130, .base 0x0c0f9563, .BTYPE (0xca, r 0, r 31, .BNE)),
   (134, .base 0x03f6d393, .SHIFTIOP (63, r 13, r 7, .SRLI)),
   (138, .base 0x00c71313, .SHIFTIOP (12, r 14, r 6, .SLLI)),
   (142, .base 0x00c35313, .SHIFTIOP (12, r 6, r 6, .SRLI)),
   (146, .compressed 0xc791, .C_BEQZ (0x6, c 7)),
   (148, .compressed 0x4285, .C_LI (0x1, r 5)),
   (150, .compressed 0x12d2, .C_SLLI (52, r 5))]

def sites4 : List (Nat × Encoding × instruction) :=
  [(152, .base 0x00536333, .RTYPE (r 5, r 6, r 6, .OR)),
   (156, .compressed 0xa011, .C_J 0x2),
   (158, .compressed 0x4785, .C_LI (0x1, r 15)),
   (160, .compressed 0x8e1e, .C_MV (r 28, r 7)),
   (162, .base 0x00f86d63, .BTYPE (0x1a, r 15, r 16, .BLTU)),
   (166, .base 0x0107e463, .BTYPE (0x8, r 16, r 15, .BLTU)),
   (170, .base 0x01137963, .BTYPE (0x12, r 17, r 6, .BGEU)),
   (174, .compressed 0x82be, .C_MV (r 5, r 15)),
   (176, .compressed 0x87c2, .C_MV (r 15, r 16)),
   (178, .compressed 0x8816, .C_MV (r 16, r 5)),
   (180, .compressed 0x829a, .C_MV (r 5, r 6)),
   (182, .compressed 0x8346, .C_MV (r 6, r 17))]

def sites5 : List (Nat × Encoding × instruction) :=
  [(184, .compressed 0x8896, .C_MV (r 17, r 5)),
   (186, .compressed 0x4e01, .C_LI (0x0, r 28)),
   (188, .compressed 0x030e, .C_SLLI (3, r 6)),
   (190, .compressed 0x088e, .C_SLLI (3, r 17)),
   (192, .base 0x410782b3, .RTYPE (r 16, r 15, r 5, .SUB)),
   (196, .base 0x02028363, .BTYPE (0x26, r 0, r 5, .BEQ)),
   (200, .base 0x04000e93, .ITYPE (0x40, r 0, r 29, .ADDI)),
   (204, .base 0x01d2fd63, .BTYPE (0x1a, r 29, r 5, .BGEU)),
   (208, .base 0x405e8eb3, .RTYPE (r 5, r 29, r 29, .SUB)),
   (212, .base 0x01d89eb3, .RTYPE (r 29, r 17, r 29, .SLL)),
   (216, .base 0x01d03eb3, .RTYPE (r 29, r 0, r 29, .SLTU)),
   (220, .base 0x0058d8b3, .RTYPE (r 5, r 17, r 17, .SRL))]

def sites6 : List (Nat × Encoding × instruction) :=
  [(224, .base 0x01d8e8b3, .RTYPE (r 29, r 17, r 17, .OR)),
   (228, .compressed 0xa019, .C_J 0x3),
   (230, .base 0x011038b3, .RTYPE (r 17, r 0, r 17, .SLTU)),
   (234, .base 0x00039f63, .BTYPE (0x1e, r 0, r 7, .BNE)),
   (238, .compressed 0x9346, .C_ADD (r 6, r 17)),
   (240, .base 0x03835293, .SHIFTIOP (56, r 6, r 5, .SRLI)),
   (244, .base 0x02028763, .BTYPE (0x2e, r 0, r 5, .BEQ)),
   (248, .base 0x00137293, .ITYPE (0x1, r 6, r 5, .ANDI)),
   (252, .base 0x00135313, .SHIFTIOP (1, r 6, r 6, .SRLI)),
   (256, .base 0x00536333, .RTYPE (r 5, r 6, r 6, .OR)),
   (260, .compressed 0x0785, .C_ADDI (0x1, r 15)),
   (262, .compressed 0xa831, .C_J 0xe)]

def sites7 : List (Nat × Encoding × instruction) :=
  [(264, .base 0x41130333, .RTYPE (r 17, r 6, r 6, .SUB)),
   (268, .base 0x00030963, .BTYPE (0x12, r 0, r 6, .BEQ)),
   (272, .base 0x03735293, .SHIFTIOP (55, r 6, r 5, .SRLI)),
   (276, .base 0x00029763, .BTYPE (0xe, r 0, r 5, .BNE)),
   (280, .compressed 0x0306, .C_SLLI (1, r 6)),
   (282, .compressed 0x17fd, .C_ADDI (0x3f, r 15)),
   (284, .compressed 0xbfd5, .C_J 0x7fa),
   (286, .compressed 0x4681, .C_LI (0x0, r 13)),
   (288, .compressed 0xa035, .C_J 0x16),
   (290, .base 0x00737293, .ITYPE (0x7, r 6, r 5, .ANDI)),
   (294, .base 0x005032b3, .RTYPE (r 5, r 0, r 5, .SLTU)),
   (298, .base 0x00566633, .RTYPE (r 5, r 12, r 12, .OR))]

def sites8 : List (Nat × Encoding × instruction) :=
  [(302, .base 0x00335293, .SHIFTIOP (3, r 6, r 5, .SRLI)),
   (306, .base 0x0012f293, .ITYPE (0x1, r 5, r 5, .ANDI)),
   (310, .compressed 0x030d, .C_ADDI (0x3, r 6)),
   (312, .compressed 0x9316, .C_ADD (r 6, r 5)),
   (314, .base 0x00335313, .SHIFTIOP (3, r 6, r 6, .SRLI)),
   (318, .compressed 0x17fd, .C_ADDI (0x3f, r 15)),
   (320, .compressed 0x17d2, .C_SLLI (52, r 15)),
   (322, .base 0x006786b3, .RTYPE (r 6, r 15, r 13, .ADD)),
   (326, .compressed 0x1e7e, .C_SLLI (63, r 28)),
   (328, .base 0x01c6e6b3, .RTYPE (r 28, r 13, r 13, .OR)),
   (332, .base 0x00162073, .CSRReg (1, r 12, r 0, .CSRRS)),
   (336, .compressed 0xe114, .C_SD (0, c 2, c 5))]

def sites9 : List (Nat × Encoding × instruction) :=
  [(338, .compressed 0x4501, .C_LI (0x0, r 10)),
   (340, .compressed 0x8082, .C_JR (r 1))]

def sites : List (Nat × Encoding × instruction) :=
  sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4 ++ sites5 ++ sites6 ++ sites7 ++ sites8 ++ sites9

theorem exactLayout : sites.map (fun (offset, encoding, _) => (offset, encoding)) = layout := by
  decide +kernel

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_SD (imm, addr, value) => some (execute_C_SD imm addr value)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | _ => none

def executeBase : instruction → SailM ExecutionResult
  | .UTYPE (imm, rd, op) => execute_UTYPE imm rd op
  | .JAL (imm, rd) => execute_JAL imm rd
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .ITYPE (imm, rs1, rd, op) => execute_ITYPE imm rs1 rd op
  | .SHIFTIOP (imm, rs1, rd, op) => execute_SHIFTIOP imm rs1 rd op
  | .RTYPE (rs2, rs1, rd, op) => execute_RTYPE rs2 rs1 rd op
  | .LOAD (imm, rs1, rd, unsigned, width) => execute_LOAD imm rs1 rd unsigned width
  | .STORE (imm, rs2, rs1, width) => execute_STORE imm rs2 rs1 width
  | .JALR (imm, rs1, rd) => execute_JALR imm rs1 rd
  | .CSRReg (1, source, .Regidx 0, .CSRRS) => Libp2p.RISCV64.FFlags.csrSetFFlags source
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | some (.ExecuteAs scalar) => executeBase scalar
  | some result => pure result
  | none => executeBase instr

/-- Retire precisely the pinned Sail instructions in the reviewed program. -/
def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

structure Observation where
  pc : BitVec 64
  fetchGranules : List (BitVec 64 × Nat)
  dataAddress : Option (BitVec 64 × Nat)

def granulesAt (pc : BitVec 64) (encoding : Encoding) : List (BitVec 64 × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def observe (base : BitVec 64) (site : Nat × Encoding) (state : Machine) : Observation :=
  let pc := base + BitVec.ofNat 64 site.1
  ⟨pc, granulesAt pc site.2,
   match site.1 with
   | 0 => (state.regs.get? .x11).map fun p => (p, 8)
   | 2 | 336 => (state.regs.get? .x10).map fun p => (p, 8)
   | _ => none⟩

/-- A trace terminates on the first transfer to the caller's return address. -/
inductive FirstReturn (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) (returned : state.regs.get? .PC = some stop) :
      FirstReturn base stop state [] state
  | next {before after final : Machine} {tail : List Observation} {instr : instruction} (site : Nat × Encoding)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ layout)
      (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.1))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.2.fetchResult before)
      (decoded : site.2.decode.run before = .ok instr before)
      (retired : (retireDecoded site.2.width instr).run before = .ok true after)
      (rest : FirstReturn base stop after tail final) :
      FirstReturn base stop before (observe base site before :: tail) final

end Libp2p.BehaviourPenalty.RISCV64
