import Arm64.Trusted.ISA.Semantics
import Reference.StreamFindProto

namespace Libp2p.StreamFindProto.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf942d403, 0x8b030003, 0xf942d804, 0xf9400025, 0xf9400426,
   0xcb0600a5, 0xd10004a5, 0x8b060026, 0x910040c6, 0xd2800007,
   0xeb0400ff, 0x54000240, 0xf9400068, 0xeb05011f, 0x54000181,
   0xd2800009, 0xeb05013f, 0x540001a0, 0x8b0900ca, 0x8b09006b,
   0x3940014a, 0x3940216b, 0xeb0b015f, 0x54000061, 0x91000529,
   0x17fffff7, 0x91022063, 0x910004e7, 0x17ffffee, 0x92800007,
   0xf9000047, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 1448),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1456),
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .ldr .W64 .X64 false .x6 (.Offset .x1 8),
   .addSubShift .W64 .SUB .x5 .x5 .x6 .LSL 0,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .addSubShift .W64 .ADD .x6 .x1 .x6 .LSL 0,
   .addSubImm .W64 .ADD .x6 .x6 16 false,
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x4 .LSL 0,
   .bCond .EQ 72,
   .ldr .W64 .X64 false .x8 (.Offset .x3 0),
   .addSubShift .W64 .SUBS .xzr .x8 .x5 .LSL 0,
   .bCond .NE 48,
   .moveWide .W64 .MOVZ .x9 0 0,
   .addSubShift .W64 .SUBS .xzr .x9 .x5 .LSL 0,
   .bCond .EQ 52,
   .addSubShift .W64 .ADD .x10 .x6 .x9 .LSL 0,
   .addSubShift .W64 .ADD .x11 .x3 .x9 .LSL 0,
   .ldr .W32 .B8 false .x10 (.Offset .x10 0),
   .ldr .W32 .B8 false .x11 (.Offset .x11 8),
   .addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0,
   .bCond .NE 12,
   .addSubImm .W64 .ADD .x9 .x9 1 false,
   .b (-36),
   .addSubImm .W64 .ADD .x3 .x3 136 false,
   .addSubImm .W64 .ADD .x7 .x7 1 false,
   .b (-72),
   .moveWide .W64 .MOVN .x7 0 0,
   .str .X64 .x7 (.Offset .x2 0),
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

end Libp2p.StreamFindProto.ARM64
