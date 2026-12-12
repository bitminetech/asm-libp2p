import Arm64.Trusted.ISA.Semantics
import Reference.PartialFlags

namespace Libp2p.PartialFlags.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9426003, 0xb4000263, 0xf9400023, 0xf9429804, 0x8b040004, 0xd2801705,
   0x9b051064, 0xf9402484, 0xf27a009f, 0x54000160, 0xf942a404, 0xf9400425,
   0x9b041463, 0xf942a804, 0x8b040004, 0xd2800805, 0x9b051063, 0xf9400063,
   0xd3431063, 0x14000002, 0xd2800003, 0xf9000043, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 1216),
   .cbz .W64 false .x3 76,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1328),
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .moveWide .W64 .MOVZ .x5 184 0,
   .dataProc3 .W64 .MADD .x4 .x3 .x5 .x4,
   .ldr .W64 .X64 false .x4 (.Offset .x4 72),
   .logicalImm .W64 .ANDS .xzr .x4 64,
   .bCond .EQ 44,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1352),
   .ldr .W64 .X64 false .x5 (.Offset .x1 8),
   .dataProc3 .W64 .MADD .x3 .x3 .x4 .x5,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1360),
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .moveWide .W64 .MOVZ .x5 64 0,
   .dataProc3 .W64 .MADD .x3 .x3 .x5 .x4,
   .ldr .W64 .X64 false .x3 (.Offset .x3 0),
   .bitfield .W64 .UBFM .x3 .x3 3 4,
   .b 8,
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

end Libp2p.PartialFlags.ARM64
