import Arm64.Trusted.ISA.Semantics
import Reference.MsTake

namespace Libp2p.MsTake.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400443, 0x8b030021, 0xf9400845, 0xf9400046, 0xf9400404, 0x91006007, 0xd2800003, 0xeb05007f, 0x54000582, 0xeb06009f, 0x54000582, 0x3863682b, 0x382468eb, 0x91000463, 0x91000484, 0xf9000404, 0xd2800008, 0xd2800009, 0xd280000a, 0xeb04011f, 0x54fffe62, 0x386868eb, 0x91000508, 0xf100291f, 0x540000e0, 0x9240196c, 0x9ac9218c, 0x8b0c014a, 0x91001d29, 0x373ffecb, 0x14000008, 0xb40000eb, 0x927f196b, 0xf102017f, 0x54000281, 0xf100289f, 0x54fffc60, 0x14000011, 0xb400020a, 0xcb0800cb, 0xeb0a017f, 0x540001a3, 0x8b08014b, 0xeb0b009f, 0x54fffb63, 0xf9000808, 0x91005c0b, 0x3864696b, 0xf100297f, 0x540000a1, 0xd280002d, 0x14000004, 0xd280000d, 0x14000002, 0xd280004d, 0xf9000c43, 0xf900104d, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x2 8),
   .addSubShift .W64 .ADD .x1 .x1 .x3 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x2 16),
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 8),
   .addSubImm .W64 .ADD .x7 .x0 24 false,
   .moveWide .W64 .MOVZ .x3 0 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x5 .LSL 0,
   .bCond .CS (176),
   .addSubShift .W64 .SUBS .xzr .x4 .x6 .LSL 0,
   .bCond .CS (176),
   .ldr .W32 .B8 false .x11 (.RegOffset .x1 .x3 .UXTX 0),
   .str .B8 .x11 (.RegOffset .x7 .x4 .UXTX 0),
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .str .X64 .x4 (.Offset .x0 8),
   .moveWide .W64 .MOVZ .x8 0 0,
   .moveWide .W64 .MOVZ .x9 0 0,
   .moveWide .W64 .MOVZ .x10 0 0,
   .addSubShift .W64 .SUBS .xzr .x8 .x4 .LSL 0,
   .bCond .CS (-52),
   .ldr .W32 .B8 false .x11 (.RegOffset .x7 .x8 .UXTX 0),
   .addSubImm .W64 .ADD .x8 .x8 1 false,
   .addSubImm .W64 .SUBS .xzr .x8 10 false,
   .bCond .EQ (28),
   .logicalImm .W64 .AND .x12 .x11 127,
   .dataProc2 .W64 .LSLV .x12 .x12 .x9,
   .addSubShift .W64 .ADD .x10 .x10 .x12 .LSL 0,
   .addSubImm .W64 .ADD .x9 .x9 7 false,
   .tbz .W32 true .x11 7 (-40),
   .b 32,
   .cbz .W64 false .x11 (28),
   .logicalImm .W64 .AND .x11 .x11 254,
   .addSubImm .W64 .SUBS .xzr .x11 128 false,
   .bCond .NE (80),
   .addSubImm .W64 .SUBS .xzr .x4 10 false,
   .bCond .EQ (-116),
   .b 68,
   .cbz .W64 false .x10 (64),
   .addSubShift .W64 .SUB .x11 .x6 .x8 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x11 .x10 .LSL 0,
   .bCond .CC (52),
   .addSubShift .W64 .ADD .x11 .x10 .x8 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x4 .x11 .LSL 0,
   .bCond .CC (-148),
   .str .X64 .x8 (.Offset .x0 16),
   .addSubImm .W64 .ADD .x11 .x0 23 false,
   .ldr .W32 .B8 false .x11 (.RegOffset .x11 .x4 .UXTX 0),
   .addSubImm .W64 .SUBS .xzr .x11 10 false,
   .bCond .NE (20),
   .moveWide .W64 .MOVZ .x13 1 0,
   .b 16,
   .moveWide .W64 .MOVZ .x13 0 0,
   .b 8,
   .moveWide .W64 .MOVZ .x13 2 0,
   .str .X64 .x3 (.Offset .x2 24),
   .str .X64 .x13 (.Offset .x2 32),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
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

end Libp2p.MsTake.ARM64
