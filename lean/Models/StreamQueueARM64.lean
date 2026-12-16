import Arm64.Trusted.ISA.Semantics
import Reference.StreamQueue
import Models.HeapFreeARM64Contract

namespace Libp2p.StreamQueue.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bd7bfd,0x910003fd,0xf9400423,0xb40003c3,0xa90107e0,0xf90013e2,0x97ffffb6,0xa94107e0,0xf94013e2,0xf9400023,0xb4000323,0xf9400824,0x8b040004,0xf9400425,0xf9403086,0xf9403487,0xb10004df,0x54000061,0xf9002c83,0x14000003,0x8b060006,0xf90000c3,0xf9003083,0x8b0500e7,0xf9003487,0x8b030003,0x91006063,0x39400044,0x39000064,0x91000442,0x91000463,0xd10004a5,0xb5ffff65,0xd2800000,0x14000002,0xd2800020,0xa8c37bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x3 (.Offset .x1 8),
   .cbz .W64 false .x3 (120),
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .bl (-296),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .cbz .W64 false .x3 (100),
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x1 8),
   .ldr .W64 .X64 false .x6 (.Offset .x4 96),
   .ldr .W64 .X64 false .x7 (.Offset .x4 104),
   .addSubImm .W64 .ADDS .xzr .x6 1 false,
   .bCond .NE 12,
   .str .X64 .x3 (.Offset .x4 88),
   .b (12),
   .addSubShift .W64 .ADD .x6 .x0 .x6 .LSL 0,
   .str .X64 .x3 (.Offset .x6 0),
   .str .X64 .x3 (.Offset .x4 96),
   .addSubShift .W64 .ADD .x7 .x7 .x5 .LSL 0,
   .str .X64 .x7 (.Offset .x4 104),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x3 24 false,
   .ldr .W32 .B8 false .x4 (.Offset .x2 0),
   .str .B8 .x4 (.Offset .x3 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .cbz .W64 true .x5 (-20),
   .moveWide .W64 .MOVZ .x0 0 0,
   .b (8),
   .moveWide .W64 .MOVZ .x0 1 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
   .ret .lr]

theorem decode_words : (words).map decode = (instructions).map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base (words) [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin (words).length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words)[i.val]

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin (words).length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some ((instructions)[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words)[i.val] = some ((instructions)[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions).length by exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.StreamQueue.ARM64
