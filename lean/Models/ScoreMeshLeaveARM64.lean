import Arm64.Trusted.ISA.Semantics
import Reference.ScoreMeshLeave
import Models.HeapFreeARM64Contract

namespace Libp2p.ScoreMeshLeave.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400064,0xb40002c4,0xf9400024,0xb4000284,0xf9400424,0x36080244,0xf9400004,0x36080204,0xf9400044,0xf9400405,0xcb050084,0xf940cc25,0xeb05009f,0x54000149,0xfd401000,0xfd40c421,0x1e612000,0x540000c5,0x1e603820,0x1e600800,0xfd401401,0x1e612800,0xfd001400,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x4 (.Offset .x3 0),
   .cbz .W64 false .x4 88,
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .cbz .W64 false .x4 80,
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .tbz .W32 false .x4 1 72,
   .ldr .W64 .X64 false .x4 (.Offset .x0 0),
   .tbz .W32 false .x4 1 64,
   .ldr .W64 .X64 false .x4 (.Offset .x2 0),
   .ldr .W64 .X64 false .x5 (.Offset .x0 8),
   .addSubShift .W64 .SUB .x4 .x4 .x5 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x1 408),
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .LS 40,
   .ldrSimd .D64 0 (.Offset .x0 32),
   .ldrSimd .D64 1 (.Offset .x1 392),
   .fpCompare 1 1 0 0 0,
   .bCond .PL 24,
   .fpDataProc2 1 0 3 1 0,
   .fpDataProc2 1 0 0 0 0,
   .ldrSimd .D64 1 (.Offset .x0 40),
   .fpDataProc2 1 1 2 0 0,
   .strSimd .D64 0 (.Offset .x0 40),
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

end Libp2p.ScoreMeshLeave.ARM64
