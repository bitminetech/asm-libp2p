import Arm64.Trusted.ISA.Semantics
import Reference.AllocSlot

namespace Libp2p.AllocSlot.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400003, 0xf9400404, 0xf9400805, 0xeb1f009f, 0x54000260,
   0x8b030026, 0xf94000c7, 0xd360fce8, 0xeb1f011f, 0x54000080,
   0x8b050063, 0xd1000484, 0x17fffff7, 0x910004e7, 0xd2c00028,
   0xaa0800e7, 0xf90000c7, 0x910020c6, 0xd10020a5, 0xeb1f00bf,
   0x54000080, 0xf90000df, 0x17fffffb, 0xd2800003, 0xf9000043,
   0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 8),
   .ldr .W64 .X64 false .x5 (.Offset .x0 16),
   .addSubShift .W64 .SUBS .xzr .x4 .xzr .LSL 0,
   .bCond .EQ 76,
   .addSubShift .W64 .ADD .x6 .x1 .x3 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x6 0),
   .bitfield .W64 .UBFM .x8 .x7 32 63,
   .addSubShift .W64 .SUBS .xzr .x8 .xzr .LSL 0,
   .bCond .EQ 16,
   .addSubShift .W64 .ADD .x3 .x3 .x5 .LSL 0,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .b (-36),
   .addSubImm .W64 .ADD .x7 .x7 1 false,
   .moveWide .W64 .MOVZ .x8 1 32,
   .logicalShift .W64 .ORR .x7 .x7 .x8 .LSL 0,
   .str .X64 .x7 (.Offset .x6 0),
   .addSubImm .W64 .ADD .x6 .x6 8 false,
   .addSubImm .W64 .SUB .x5 .x5 8 false,
   .addSubShift .W64 .SUBS .xzr .x5 .xzr .LSL 0,
   .bCond .EQ 16,
   .str .X64 .xzr (.Offset .x6 0),
   .b (-20),
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .x2 0),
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

end Libp2p.AllocSlot.ARM64
