import Arm64.Trusted.ISA.Semantics
import Reference.ConnProposeMuxer
import Models.HeapFreeARM64Contract

namespace Libp2p.ConnProposeMuxer.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9404c05,0xf10b78bf,0x540002e8,0xf9400406,0xb27c00c6,0xf9400047,0xf24000ff,0x54000041,0xb27900c6,0xf27900df,0x54000040,0x9100a021,0xf9000406,0x910088a7,0xf9004c07,0x91028004,0x8b050085,0xd2800443,0xd2800002,0xeb03005f,0x540000e0,0x38626826,0x382268a6,0x91000442,0x17fffffb,0xd2800020,0xd65f03c0,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x5 (.Offset .x0 152),
   .addSubImm .W64 .SUBS .xzr .x5 734 false,
   .bCond .HI 92,
   .ldr .W64 .X64 false .x6 (.Offset .x0 8),
   .logicalImm .W64 .ORR .x6 .x6 16,
   .ldr .W64 .X64 false .x7 (.Offset .x2 0),
   .logicalImm .W64 .ANDS .xzr .x7 1,
   .bCond .NE 8,
   .logicalImm .W64 .ORR .x6 .x6 128,
   .logicalImm .W64 .ANDS .xzr .x6 128,
   .bCond .EQ 8,
   .addSubImm .W64 .ADD .x1 .x1 40 false,
   .str .X64 .x6 (.Offset .x0 8),
   .addSubImm .W64 .ADD .x7 .x5 34 false,
   .str .X64 .x7 (.Offset .x0 152),
   .addSubImm .W64 .ADD .x4 .x0 160 false,
   .addSubShift .W64 .ADD .x5 .x4 .x5 .LSL 0,
   .moveWide .W64 .MOVZ .x3 34 0,
   .moveWide .W64 .MOVZ .x2 0 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0,
   .bCond .EQ 28,
   .ldr .W32 .B8 false .x6 (.RegOffset .x1 .x2 .UXTX 0),
   .str .B8 .x6 (.RegOffset .x5 .x2 .UXTX 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .b (-20),
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.ConnProposeMuxer.ARM64
