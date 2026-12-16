import Arm64.Trusted.ISA.Semantics
import Reference.GSPush
import Models.HeapFreeARM64Contract

namespace Libp2p.GSPush.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9400422,0x8b020002,0xf9400043,0xd360fc63,0xf100047f,0x54000401,0xf9402443,0xf27f007f,0x540003a0,0xf9402843,0xb100047f,0x54000340,0xf9429004,0xd2802e05,0x9b051064,0x8b040004,0xf9403485,0xf9416806,0xeb0600bf,0x54000248,0xf9400026,0x8b060007,0xf94004e7,0x8b0700a5,0xf9403088,0xb100051f,0x54000060,0x8b080008,0x14000002,0x91016088,0xf9000106,0xf9003086,0xf9003485,0xd2800022,0xf9000422,0xd2800000,0x14000003,0xf900043f,0x97ffcd80,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x2 (.Offset .x1 8),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .bitfield .W64 .UBFM .x3 .x3 32 63,
   .addSubImm .W64 .SUBS .xzr .x3 1 false,
   .bCond .NE 128,
   .ldr .W64 .X64 false .x3 (.Offset .x2 72),
   .logicalImm .W64 .ANDS .xzr .x3 2,
   .bCond .EQ 116,
   .ldr .W64 .X64 false .x3 (.Offset .x2 80),
   .addSubImm .W64 .ADDS .xzr .x3 1 false,
   .bCond .EQ 104,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1312),
   .moveWide .W64 .MOVZ .x5 368 0,
   .dataProc3 .W64 .MADD .x4 .x3 .x5 .x4,
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 104),
   .ldr .W64 .X64 false .x6 (.Offset .x0 720),
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .HI 72,
   .ldr .W64 .X64 false .x6 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x7 .x0 .x6 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x7 8),
   .addSubShift .W64 .ADD .x5 .x5 .x7 .LSL 0,
   .ldr .W64 .X64 false .x8 (.Offset .x4 96),
   .addSubImm .W64 .ADDS .xzr .x8 1 false,
   .bCond .EQ 12,
   .addSubShift .W64 .ADD .x8 .x0 .x8 .LSL 0,
   .b (8),
   .addSubImm .W64 .ADD .x8 .x4 88 false,
   .str .X64 .x6 (.Offset .x8 0),
   .str .X64 .x6 (.Offset .x4 96),
   .str .X64 .x5 (.Offset .x4 104),
   .moveWide .W64 .MOVZ .x2 1 0,
   .str .X64 .x2 (.Offset .x1 8),
   .moveWide .W64 .MOVZ .x0 0 0,
   .b (12),
   .str .X64 .xzr (.Offset .x1 8),
   .bl (-51712),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32),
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

end Libp2p.GSPush.ARM64
