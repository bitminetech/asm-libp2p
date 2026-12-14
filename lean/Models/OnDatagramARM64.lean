import Arm64.Trusted.ISA.Semantics
import Reference.OnDatagram

namespace Libp2p.OnDatagram.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400002, 0xf9400403, 0xf9400804, 0xf9400025,
   0xd2800026, 0x8b040063, 0xcb030042, 0xeb05005f,
   0x540001e3, 0x8b030003, 0x8b050084, 0xf9000804,
   0xf9000065, 0xf9000466, 0xd2800202, 0xeb05005f,
   0x540000a0, 0xf8626826, 0xf8226866, 0x91002042, 0x17fffffb,
   0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .ldr .W64 .X64 false .x4 (.Offset .x0 16),
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x6 1 0,
   .addSubShift .W64 .ADD .x3 .x3 .x4 .LSL 0,
   .addSubShift .W64 .SUB .x2 .x2 .x3 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x5 .LSL 0,
   .bCond .CC 60,
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .str .X64 .x4 (.Offset .x0 16),
   .str .X64 .x5 (.Offset .x3 0),
   .str .X64 .x6 (.Offset .x3 8),
   .moveWide .W64 .MOVZ .x2 16 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x5 .LSL 0,
   .bCond .EQ 20,
   .ldr .W64 .X64 false .x6 (.RegOffset .x1 .x2 .UXTX 0),
   .str .X64 .x6 (.RegOffset .x3 .x2 .UXTX 0),
   .addSubImm .W64 .ADD .x2 .x2 8 false,
   .b (-20),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 1 0,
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

end Libp2p.OnDatagram.ARM64
