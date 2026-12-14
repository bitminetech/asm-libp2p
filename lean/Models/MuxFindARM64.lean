import Arm64.Trusted.ISA.Semantics
import Reference.MuxFind

namespace Libp2p.MuxFind.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9429003, 0xf9400024, 0xf9400425, 0xf9400826,
   0xd2802e07, 0x9280000b, 0xeb0b009f, 0x54000180,
   0x9b070c88, 0x8b080009, 0xf940092a, 0xeb05015f,
   0x540000a1, 0xf9400d2a, 0x9240014a, 0xeb06015f,
   0x54000080, 0xf9403924, 0x17fffff4, 0xd2800008,
   0xf9000048, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 1312),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .ldr .W64 .X64 false .x5 (.Offset .x1 8),
   .ldr .W64 .X64 false .x6 (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x7 368 0,
   .moveWide .W64 .MOVN .x11 0 0,
   .addSubShift .W64 .SUBS .xzr .x4 .x11 .LSL 0,
   .bCond .EQ 48,
   .dataProc3 .W64 .MADD .x8 .x4 .x7 .x3,
   .addSubShift .W64 .ADD .x9 .x0 .x8 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x9 16),
   .addSubShift .W64 .SUBS .xzr .x10 .x5 .LSL 0,
   .bCond .NE 20,
   .ldr .W64 .X64 false .x10 (.Offset .x9 24),
   .logicalImm .W64 .AND .x10 .x10 1,
   .addSubShift .W64 .SUBS .xzr .x10 .x6 .LSL 0,
   .bCond .EQ 16,
   .ldr .W64 .X64 false .x4 (.Offset .x9 112),
   .b (-48),
   .moveWide .W64 .MOVZ .x8 0 0,
   .str .X64 .x8 (.Offset .x2 0),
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

end Libp2p.MuxFind.ARM64
