import Arm64.Trusted.ISA.Semantics
import Reference.ScoreDelivery
import Models.HeapFreeARM64Contract

namespace Libp2p.ScoreDelivery.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400422,0xf941cc03,0xb4000123,0xf942a003,0xd2803904,0x9b040c43,0x8b030003,0xf9400064,0xb4000064,0xf9400464,0x37080064,0xd2800000,0xd65f03c0,0xaa0303e6,0xf9400023,0xf942a404,0x9b040862,0xf942a803,0xd2800804,0x9b040c43,0x8b030000,0xf9400822,0x1e6e1002,0xb40000c2,0xfd400c00,0x1e622800,0xfd40b8c1,0x1e615800,0xfd000c00,0xf9400003,0x360ffda3,0xfd401000,0x1e622800,0xfd40c8c1,0x1e615800,0xfd001000,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x1 8),
   .ldr .W64 .X64 false .x3 (.Offset .x0 920),
   .cbz .W64 false .x3 36,
   .ldr .W64 .X64 false .x3 (.Offset .x0 1344),
   .moveWide .W64 .MOVZ .x4 456 0,
   .dataProc3 .W64 .MADD .x3 .x2 .x4 .x3,
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x3 0),
   .cbz .W64 false .x4 12,
   .ldr .W64 .X64 false .x4 (.Offset .x3 8),
   .tbz .W32 true .x4 1 12,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .logicalShift .W64 .ORR .x6 .xzr .x3 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1352),
   .dataProc3 .W64 .MADD .x2 .x3 .x4 .x2,
   .ldr .W64 .X64 false .x3 (.Offset .x0 1360),
   .moveWide .W64 .MOVZ .x4 64 0,
   .dataProc3 .W64 .MADD .x3 .x2 .x4 .x3,
   .addSubShift .W64 .ADD .x0 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x2 (.Offset .x1 16),
   .fpImm 1 112 2,
   .cbz .W64 false .x2 24,
   .ldrSimd .D64 0 (.Offset .x0 24),
   .fpDataProc2 1 2 2 0 0,
   .ldrSimd .D64 1 (.Offset .x6 368),
   .fpDataProc2 1 1 5 0 0,
   .strSimd .D64 0 (.Offset .x0 24),
   .ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .tbz .W32 false .x3 1 (-76),
   .ldrSimd .D64 0 (.Offset .x0 32),
   .fpDataProc2 1 2 2 0 0,
   .ldrSimd .D64 1 (.Offset .x6 400),
   .fpDataProc2 1 1 5 0 0,
   .strSimd .D64 0 (.Offset .x0 32),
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

end Libp2p.ScoreDelivery.ARM64
