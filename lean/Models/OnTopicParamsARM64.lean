import Arm64.Trusted.ISA.Semantics
import Reference.OnTopicParams

namespace Libp2p.OnTopicParams.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xb10004ff, 0x54000381, 0xd2803908, 0x9b087c88, 0xcb080063, 0xd2800007, 0xeb0400ff, 0x540000c0, 0xf9400068, 0xb40000c8, 0x91072063, 0x910004e7, 0x17fffffa, 0x92800007, 0x1400000c, 0xd2800028, 0xf9000068, 0xd2800048, 0xf9000468, 0x91004063, 0xd2800008, 0xf8686829, 0xf8286869, 0x91002108, 0xf106e11f, 0x54ffff81, 0xf9000047, 0xd2800000, 0xd65f03c0, 0xf9400468, 0xb27f0108, 0xf9000468, 0x91004063, 0xd2802608, 0x17fffff3]

def instructions : List Instr :=
  [.addSubImm .W64 .ADDS .xzr .x7 1 false,
   .bCond .NE 112,
   .moveWide .W64 .MOVZ .x8 456 0,
   .dataProc3 .W64 .MADD .x8 .x4 .x8 .xzr,
   .addSubShift .W64 .SUB .x3 .x3 .x8 .LSL 0,
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x4 .LSL 0,
   .bCond .EQ 24,
   .ldr .W64 .X64 false .x8 (.Offset .x3 0),
   .cbz .W64 false .x8 24,
   .addSubImm .W64 .ADD .x3 .x3 456 false,
   .addSubImm .W64 .ADD .x7 .x7 1 false,
   .b (-24),
   .moveWide .W64 .MOVN .x7 0 0,
   .b 48,
   .moveWide .W64 .MOVZ .x8 1 0,
   .str .X64 .x8 (.Offset .x3 0),
   .moveWide .W64 .MOVZ .x8 2 0,
   .str .X64 .x8 (.Offset .x3 8),
   .addSubImm .W64 .ADD .x3 .x3 16 false,
   .moveWide .W64 .MOVZ .x8 0 0,
   .ldr .W64 .X64 false .x9 (.RegOffset .x1 .x8 .UXTX 0),
   .str .X64 .x9 (.RegOffset .x3 .x8 .UXTX 0),
   .addSubImm .W64 .ADD .x8 .x8 8 false,
   .addSubImm .W64 .SUBS .xzr .x8 440 false,
   .bCond .NE (-16),
   .str .X64 .x7 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .ldr .W64 .X64 false .x8 (.Offset .x3 8),
   .logicalImm .W64 .ORR .x8 .x8 2,
   .str .X64 .x8 (.Offset .x3 8),
   .addSubImm .W64 .ADD .x3 .x3 16 false,
   .moveWide .W64 .MOVZ .x8 304 0,
   .b (-52)]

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

end Libp2p.OnTopicParams.ARM64
