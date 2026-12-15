import Arm64.Trusted.ISA.Semantics
import Reference.PromiseKeep

namespace Libp2p.PromiseKeep.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xd2808003, 0x92800004, 0xf9400002, 0xeb1f007f, 0x54000320,
   0xf9400025, 0xeb0400bf, 0x54000260, 0xf9400825, 0xeb0200bf,
   0x54000201, 0xd2800006, 0xd2800007, 0xeb0200df, 0x54000120,
   0x8b060008, 0x8b060029, 0x39402108, 0x39406129, 0xca090108,
   0xaa0800e7, 0x910004c6, 0x17fffff7, 0xeb1f00ff, 0x54000041,
   0xf9000024, 0x9100e021, 0xd1000463, 0x17ffffe7, 0xd2800000,
   0xd65f03c0]

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ .x3 1024 0,
   .moveWide .W64 .MOVN .x4 0 0,
   .ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .addSubShift .W64 .SUBS .xzr .x3 .xzr .LSL 0,
   .bCond .EQ 100,
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .xzr .x5 .x4 .LSL 0,
   .bCond .EQ 76,
   .ldr .W64 .X64 false .x5 (.Offset .x1 16),
   .addSubShift .W64 .SUBS .xzr .x5 .x2 .LSL 0,
   .bCond .NE 64,
   .moveWide .W64 .MOVZ .x6 0 0,
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x6 .x2 .LSL 0,
   .bCond .EQ 36,
   .addSubShift .W64 .ADD .x8 .x0 .x6 .LSL 0,
   .addSubShift .W64 .ADD .x9 .x1 .x6 .LSL 0,
   .ldr .W32 .B8 false .x8 (.Offset .x8 8),
   .ldr .W32 .B8 false .x9 (.Offset .x9 24),
   .logicalShift .W64 .EOR .x8 .x8 .x9 .LSL 0,
   .logicalShift .W64 .ORR .x7 .x7 .x8 .LSL 0,
   .addSubImm .W64 .ADD .x6 .x6 1 false,
   .b (-36),
   .addSubShift .W64 .SUBS .xzr .x7 .xzr .LSL 0,
   .bCond .NE 8,
   .str .X64 .x4 (.Offset .x1 0),
   .addSubImm .W64 .ADD .x1 .x1 56 false,
   .addSubImm .W64 .SUB .x3 .x3 1 false,
   .b (-100),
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

end Libp2p.PromiseKeep.ARM64
