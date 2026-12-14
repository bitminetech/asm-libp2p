import Arm64.Trusted.ISA.Semantics
import Reference.MsProtoPut

namespace Libp2p.MsProtoPut.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400003, 0xf9400404, 0x8b040021, 0x91000464,
   0x39002044, 0x91002445, 0xf102009f, 0x540000a3,
   0xd2800026, 0x390000a6, 0x910004a5, 0x91000484,
   0x91000484, 0xf9000044, 0xd2800002, 0xeb03005f,
   0x540000a0, 0x38626826, 0x382268a6, 0x91000442, 0x17fffffb,
   0xd2800146, 0x382268a6, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 8),
   .addSubShift .W64 .ADD .x1 .x1 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x4 .x3 1 false,
   .str .B8 .x4 (.Offset .x2 8),
   .addSubImm .W64 .ADD .x5 .x2 9 false,
   .addSubImm .W64 .SUBS .xzr .x4 128 false,
   .bCond .CC 20,
   .moveWide .W64 .MOVZ .x6 1 0,
   .str .B8 .x6 (.Offset .x5 0),
   .addSubImm .W64 .ADD .x5 .x5 1 false,
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .addSubImm .W64 .ADD .x4 .x4 1 false,
   .str .X64 .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x2 0 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0,
   .bCond .EQ 20,
   .ldr .W32 .B8 false .x6 (.RegOffset .x1 .x2 .UXTX 0),
   .str .B8 .x6 (.RegOffset .x5 .x2 .UXTX 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .b (-20),
   .moveWide .W64 .MOVZ .x6 10 0,
   .str .B8 .x6 (.RegOffset .x5 .x2 .UXTX 0),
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

end Libp2p.MsProtoPut.ARM64
