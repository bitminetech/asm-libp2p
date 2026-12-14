import Arm64.Trusted.ISA.Semantics
import Reference.IpCount

namespace Libp2p.IpCount.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9429803, 0xf9429c04, 0xf9400025, 0xf9400429, 0xf940082a, 0xd2800006,
   0xb4000244, 0x8b030007, 0xb94004e8, 0x7100051f, 0x54000161, 0xf94030e8,
   0xeb05011f, 0x54000101, 0xf94034e8, 0xeb09011f, 0x540000a1, 0xf94038e8,
   0xeb0a011f, 0x54000041, 0x910004c6, 0x9102e063, 0xd1000484, 0x17ffffef,
   0xf9000046, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 1328),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1336),
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .ldr .W64 .X64 false .x9 (.Offset .x1 8),
   .ldr .W64 .X64 false .x10 (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x6 0 0,
   .cbz .W64 false .x4 72,
   .addSubShift .W64 .ADD .x7 .x0 .x3 .LSL 0,
   .ldr .W32 .W32 false .x8 (.Offset .x7 4),
   .addSubImm .W32 .SUBS .xzr .x8 1 false,
   .bCond .NE 44,
   .ldr .W64 .X64 false .x8 (.Offset .x7 96),
   .addSubShift .W64 .SUBS .xzr .x8 .x5 .LSL 0,
   .bCond .NE 32,
   .ldr .W64 .X64 false .x8 (.Offset .x7 104),
   .addSubShift .W64 .SUBS .xzr .x8 .x9 .LSL 0,
   .bCond .NE 20,
   .ldr .W64 .X64 false .x8 (.Offset .x7 112),
   .addSubShift .W64 .SUBS .xzr .x8 .x10 .LSL 0,
   .bCond .NE 8,
   .addSubImm .W64 .ADD .x6 .x6 1 false,
   .addSubImm .W64 .ADD .x3 .x3 184 false,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .b (-68), .str .X64 .x6 (.Offset .x2 0), .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.IpCount.ARM64
