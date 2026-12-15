import Arm64.Trusted.ISA.Semantics
import Reference.IdxDel

namespace Libp2p.IdxDel.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400023, 0xf9400424, 0xf9400825, 0xaa0303e6, 0xaa0403e8, 0x9b050909, 0xf940012a, 0x91002129, 0xd28464ab, 0xf2b0844b, 0xf2d39c8b, 0xf2f97e4b, 0xd280366c, 0xf2c0200c, 0xb40000ea, 0x3940012d, 0xca0d016b, 0x9b0c7d6b, 0x91000529, 0xd100054a, 0x17fffffa, 0xd2800009, 0xd280080a, 0xd37ffd6c, 0x8b0b016b, 0x8b090589, 0xeb03012c, 0x9a892189, 0xf100054a, 0x54ffff41, 0xeb0300df, 0x540001c1, 0xaa0903e7, 0xb8677808, 0xb4000348, 0xd1000508, 0xeb0300df, 0x54fffc01, 0xeb04011f, 0x54000041, 0xaa0703e6, 0x910004e7, 0xeb0300ff, 0x9a8723e7, 0x17fffff5, 0xeb0700df, 0x540000c8, 0xeb06013f, 0x54000109, 0xeb07013f, 0x540000c8, 0x17fffff6, 0xeb06013f, 0x54fffe88, 0xeb07013f, 0x54fffe49, 0x91000508, 0xb8267808, 0xaa0703e6, 0x17ffffee, 0xeb0300df, 0x54000040, 0xb826781f, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .ldr .W64 .X64 false .x4 (.Offset .x1 0x8),
   .ldr .W64 .X64 false .x5 (.Offset .x1 0x10),
   .logicalShift .W64 .ORR .x6 .xzr .x3 .LSL 0,
   .logicalShift .W64 .ORR .x8 .xzr .x4 .LSL 0,
   .dataProc3 .W64 .MADD .x9 .x8 .x5 .x2,
   .ldr .W64 .X64 false .x10 (.Offset .x9 0),
   .addSubImm .W64 .ADD .x9 .x9 0x8 false,
   .moveWide .W64 .MOVZ .x11 0x2325 0,
   .moveWide .W64 .MOVK .x11 0x8422 16,
   .moveWide .W64 .MOVK .x11 0x9ce4 32,
   .moveWide .W64 .MOVK .x11 0xcbf2 48,
   .moveWide .W64 .MOVZ .x12 0x1b3 0,
   .moveWide .W64 .MOVK .x12 0x100 32,
   .cbz .W64 false .x10 (28),
   .ldr .W32 .B8 false .x13 (.Offset .x9 0),
   .logicalShift .W64 .EOR .x11 .x11 .x13 .LSL 0,
   .dataProc3 .W64 .MADD .x11 .x11 .x12 .xzr,
   .addSubImm .W64 .ADD .x9 .x9 0x1 false,
   .addSubImm .W64 .SUB .x10 .x10 0x1 false,
   .b (-24),
   .moveWide .W64 .MOVZ .x9 0x0 0,
   .moveWide .W64 .MOVZ .x10 0x40 0,
   .bitfield .W64 .UBFM .x12 .x11 63 63,
   .addSubShift .W64 .ADD .x11 .x11 .x11 .LSL 0,
   .addSubShift .W64 .ADD .x9 .x12 .x9 .LSL 1,
   .addSubShift .W64 .SUBS .x12 .x9 .x3 .LSL 0,
   .condSelect .W64 .CSEL .x9 .x12 .x9 .CS,
   .addSubImm .W64 .SUBS .x10 .x10 0x1 false,
   .bCond .NE (-24),
   .addSubShift .W64 .SUBS .xzr .x6 .x3 .LSL 0,
   .bCond .NE (56),
   .logicalShift .W64 .ORR .x7 .xzr .x9 .LSL 0,
   .ldr .W32 .W32 false .x8 (.RegOffset .x0 .x7 .UXTX 2),
   .cbz .W64 false .x8 (104),
   .addSubImm .W64 .SUB .x8 .x8 0x1 false,
   .addSubShift .W64 .SUBS .xzr .x6 .x3 .LSL 0,
   .bCond .NE (-128),
   .addSubShift .W64 .SUBS .xzr .x8 .x4 .LSL 0,
   .bCond .NE (8),
   .logicalShift .W64 .ORR .x6 .xzr .x7 .LSL 0,
   .addSubImm .W64 .ADD .x7 .x7 0x1 false,
   .addSubShift .W64 .SUBS .xzr .x7 .x3 .LSL 0,
   .condSelect .W64 .CSEL .x7 .xzr .x7 .CS,
   .b (-44),
   .addSubShift .W64 .SUBS .xzr .x6 .x7 .LSL 0,
   .bCond .HI (24),
   .addSubShift .W64 .SUBS .xzr .x9 .x6 .LSL 0,
   .bCond .LS (32),
   .addSubShift .W64 .SUBS .xzr .x9 .x7 .LSL 0,
   .bCond .HI (24),
   .b (-40),
   .addSubShift .W64 .SUBS .xzr .x9 .x6 .LSL 0,
   .bCond .HI (-48),
   .addSubShift .W64 .SUBS .xzr .x9 .x7 .LSL 0,
   .bCond .LS (-56),
   .addSubImm .W64 .ADD .x8 .x8 0x1 false,
   .str .W32 .x8 (.RegOffset .x0 .x6 .UXTX 2),
   .logicalShift .W64 .ORR .x6 .xzr .x7 .LSL 0,
   .b (-72),
   .addSubShift .W64 .SUBS .xzr .x6 .x3 .LSL 0,
   .bCond .EQ (8),
   .str .W32 .xzr (.RegOffset .x0 .x6 .UXTX 2),
   .moveWide .W64 .MOVZ .x0 0x0 0,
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

end Libp2p.IdxDel.ARM64
