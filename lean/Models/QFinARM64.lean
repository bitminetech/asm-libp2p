import Arm64.Trusted.ISA.Semantics
import Reference.QFin
import Models.HeapFreeARM64Contract

namespace Libp2p.QFin.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400842,0x2a0203e3,0xf9429404,0xeb04007f,0x54000202,0xf942e805,0x8b050005,0xb86378a3,0xeb04007f,0x54000162,0xf9429004,0xd2802e05,0x9b051064,0x8b040000,0xf9400004,0xd360fc85,0xb4000085,0xf9400805,0xeb0200bf,0x54000060,0xd2800000,0xd65f03c0,0xd3607c84,0xaa030082]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x2 16),
   .logicalShift .W32 .ORR .x3 .xzr .x2 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1320),
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .CS 64,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1488),
   .addSubShift .W64 .ADD .x5 .x0 .x5 .LSL 0,
   .ldr .W32 .W32 false .x3 (.RegOffset .x5 .x3 .UXTX 2),
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .CS 44,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1312),
   .moveWide .W64 .MOVZ .x5 368 0,
   .dataProc3 .W64 .MADD .x4 .x3 .x5 .x4,
   .addSubShift .W64 .ADD .x0 .x0 .x4 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x0 0),
   .bitfield .W64 .UBFM .x5 .x4 32 63,
   .cbz .W64 false .x5 16,
   .ldr .W64 .X64 false .x5 (.Offset .x0 16),
   .addSubShift .W64 .SUBS .xzr .x5 .x2 .LSL 0,
   .bCond .EQ 12,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .bitfield .W64 .UBFM .x4 .x4 32 31,
   .logicalShift .W64 .ORR .x2 .x4 .x3 .LSL 0]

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

end Libp2p.QFin.ARM64
