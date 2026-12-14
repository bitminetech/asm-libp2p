import Arm64.Trusted.ISA.Semantics
import Reference.ConnPending

namespace Libp2p.ConnPending.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9429003, 0xf942f824, 0xd2800027, 0xf942ec2a,
   0xb50003ea, 0xf943302a, 0xb50003aa, 0xd2802e05,
   0x92800006, 0xd28024cc, 0xd280010d, 0xeb06009f,
   0x540002c0, 0x9b050c88, 0x8b080009, 0xf9400d2a,
   0x8a0c014b, 0xb500024b, 0x927d054b, 0xeb0d017f,
   0x540001e0, 0xf940292a, 0x9270bd4b, 0xb500018b,
   0xf9402d2a, 0xeb06015f, 0x540000c0, 0xf940042a,
   0x927f014b, 0xb40000cb, 0xf940212a, 0xb500008a,
   0xf9403924, 0x17ffffea, 0xd2800007, 0xf9000047,
   0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 1312),
   .ldr .W64 .X64 false .x4 (.Offset .x1 1520),
   .moveWide .W64 .MOVZ .x7 1 0,
   .ldr .W64 .X64 false .x10 (.Offset .x1 1496),
   .cbz .W64 true .x10 124,
   .ldr .W64 .X64 false .x10 (.Offset .x1 1632),
   .cbz .W64 true .x10 116,
   .moveWide .W64 .MOVZ .x5 368 0,
   .moveWide .W64 .MOVN .x6 0 0,
   .moveWide .W64 .MOVZ .x12 294 0,
   .moveWide .W64 .MOVZ .x13 8 0,
   .addSubShift .W64 .SUBS .xzr .x4 .x6 .LSL 0,
   .bCond .EQ 88,
   .dataProc3 .W64 .MADD .x8 .x4 .x5 .x3,
   .addSubShift .W64 .ADD .x9 .x0 .x8 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x9 24),
   .logicalShift .W64 .AND .x11 .x10 .x12 .LSL 0,
   .cbz .W64 true .x11 72,
   .logicalImm .W64 .AND .x11 .x10 24,
   .addSubShift .W64 .SUBS .xzr .x11 .x13 .LSL 0,
   .bCond .EQ 60,
   .ldr .W64 .X64 false .x10 (.Offset .x9 80),
   .logicalImm .W64 .AND .x11 .x10 0xffffffffffff0000,
   .cbz .W64 true .x11 48,
   .ldr .W64 .X64 false .x10 (.Offset .x9 88),
   .addSubShift .W64 .SUBS .xzr .x10 .x6 .LSL 0,
   .bCond .EQ 24,
   .ldr .W64 .X64 false .x10 (.Offset .x1 8),
   .logicalImm .W64 .AND .x11 .x10 2,
   .cbz .W64 false .x11 24,
   .ldr .W64 .X64 false .x10 (.Offset .x9 64),
   .cbz .W64 true .x10 16,
   .ldr .W64 .X64 false .x4 (.Offset .x9 112),
   .b (-88),
   .moveWide .W64 .MOVZ .x7 0 0,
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

end Libp2p.ConnPending.ARM64
