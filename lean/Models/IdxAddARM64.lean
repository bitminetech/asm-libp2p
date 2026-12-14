import Arm64.Trusted.ISA.Semantics
import Reference.IdxAdd

namespace Libp2p.IdxAdd.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400423, 0xf9400822, 0xf9400021, 0xd2800004, 0xd2800805,
   0xd37ffc66, 0x8b030063, 0x8b0404c4, 0xeb010086, 0x9a8420c4,
   0xf10004a5, 0x54ffff41, 0x11000442, 0xb8647805, 0x340000a5, 0x91000484, 0xeb01009f,
   0x9a8423e4, 0x17fffffb, 0xb8247802, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 8),
   .ldr .W64 .X64 false .x2 (.Offset .x1 16),
   .ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x4 0 0,
   .moveWide .W64 .MOVZ .x5 64 0,
   .bitfield .W64 .UBFM .x6 .x3 63 63,
   .addSubShift .W64 .ADD .x3 .x3 .x3 .LSL 0,
   .addSubShift .W64 .ADD .x4 .x6 .x4 .LSL 1,
   .addSubShift .W64 .SUBS .x6 .x4 .x1 .LSL 0,
   .condSelect .W64 .CSEL .x4 .x6 .x4 .CS,
   .addSubImm .W64 .SUBS .x5 .x5 1 false,
   .bCond .NE (-24),
   .addSubImm .W32 .ADD .x2 .x2 1 false,
   .ldr .W32 .W32 false .x5 (.RegOffset .x0 .x4 .UXTX 2),
   .cbz .W32 false .x5 20,
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .addSubShift .W64 .SUBS .xzr .x4 .x1 .LSL 0,
   .condSelect .W64 .CSEL .x4 .xzr .x4 .CS,
   .b (-20),
   .str .W32 .x2 (.RegOffset .x0 .x4 .UXTX 2),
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

end Libp2p.IdxAdd.ARM64
