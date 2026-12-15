import Arm64.Trusted.ISA.Semantics
import Reference.PromiseAdd

namespace Libp2p.PromiseAdd.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xd2808003, 0x92800004, 0xeb1f007f, 0x540002e0, 0xf9400025,
   0xeb0400bf, 0x54000080, 0x9100e021, 0xd1000463, 0x17fffff9,
   0xf9400005, 0xf9000025, 0xf9400405, 0xf9401c06, 0x8b0600a5,
   0xf9000425, 0xf9400805, 0xf9000825, 0xf9400c05, 0xf9000c25,
   0xf9401005, 0xf9001025, 0xf9401405, 0xf9001425, 0xf9401805,
   0xf9001825, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ .x3 1024 0,
   .moveWide .W64 .MOVN .x4 0 0,
   .addSubShift .W64 .SUBS .xzr .x3 .xzr .LSL 0,
   .bCond .EQ 92,
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .xzr .x5 .x4 .LSL 0,
   .bCond .EQ 16,
   .addSubImm .W64 .ADD .x1 .x1 56 false,
   .addSubImm .W64 .SUB .x3 .x3 1 false,
   .b (-28),
   .ldr .W64 .X64 false .x5 (.Offset .x0 0),
   .str .X64 .x5 (.Offset .x1 0),
   .ldr .W64 .X64 false .x5 (.Offset .x0 8),
   .ldr .W64 .X64 false .x6 (.Offset .x0 56),
   .addSubShift .W64 .ADD .x5 .x5 .x6 .LSL 0,
   .str .X64 .x5 (.Offset .x1 8),
   .ldr .W64 .X64 false .x5 (.Offset .x0 16),
   .str .X64 .x5 (.Offset .x1 16),
   .ldr .W64 .X64 false .x5 (.Offset .x0 24),
   .str .X64 .x5 (.Offset .x1 24),
   .ldr .W64 .X64 false .x5 (.Offset .x0 32),
   .str .X64 .x5 (.Offset .x1 32),
   .ldr .W64 .X64 false .x5 (.Offset .x0 40),
   .str .X64 .x5 (.Offset .x1 40),
   .ldr .W64 .X64 false .x5 (.Offset .x0 48),
   .str .X64 .x5 (.Offset .x1 48),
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

end Libp2p.PromiseAdd.ARM64
