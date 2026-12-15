import Arm64.Trusted.ISA.Semantics
import Reference.PeerId

namespace Libp2p.PeerId.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400003, 0xf9400404, 0x8b040021, 0x3900205f, 0x91001064,
   0x39002444, 0xd2800106, 0x39002846, 0xd1007c64, 0x39002c44,
   0xd2800246, 0x39003046, 0x39003443, 0x91001864, 0xf9000044,
   0x91003845, 0xd2800002, 0xeb03005f, 0x540000a0, 0x38626826,
   0x382268a6, 0x91000442, 0x17fffffb, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 8),
   .addSubShift .W64 .ADD .x1 .x1 .x4 .LSL 0,
   .str .B8 .xzr (.Offset .x2 8),
   .addSubImm .W64 .ADD .x4 .x3 4 false,
   .str .B8 .x4 (.Offset .x2 9),
   .moveWide .W64 .MOVZ .x6 8 0,
   .str .B8 .x6 (.Offset .x2 10),
   .addSubImm .W64 .SUB .x4 .x3 31 false,
   .str .B8 .x4 (.Offset .x2 11),
   .moveWide .W64 .MOVZ .x6 18 0,
   .str .B8 .x6 (.Offset .x2 12),
   .str .B8 .x3 (.Offset .x2 13),
   .addSubImm .W64 .ADD .x4 .x3 6 false,
   .str .X64 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x5 .x2 14 false,
   .moveWide .W64 .MOVZ .x2 0 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0,
   .bCond .EQ 20,
   .ldr .W32 .B8 false .x6 (.RegOffset .x1 .x2 .UXTX 0),
   .str .B8 .x6 (.RegOffset .x5 .x2 .UXTX 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .b (-20),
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

end Libp2p.PeerId.ARM64
