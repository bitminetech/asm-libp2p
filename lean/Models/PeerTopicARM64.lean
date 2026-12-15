import Arm64.Trusted.ISA.Semantics
import Reference.PeerTopic

namespace Libp2p.PeerTopic.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400823, 0x9100bc64, 0x927df084, 0xf9400405, 0xf9400806, 0x8b0600a5, 0xf9400007, 0xcb0500e7, 0xeb0400ff, 0x54000323, 0x8b050005, 0xf9400047, 0xf9400448, 0x8b0400c6, 0xf9000806, 0xf90000a4, 0xd2800266, 0xf90004a6, 0xf90008a7, 0xf9000ca8, 0xd1002084, 0xf82468bf, 0xf90010a3, 0x91008021, 0x9100a0a5, 0xd2800002, 0xeb03005f, 0x540000a0, 0x38626826, 0x382268a6, 0x91000442, 0x17fffffb, 0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x1 16),
   .addSubImm .W64 .ADD .x4 .x3 47 false,
   .logicalImm .W64 .AND .x4 .x4 0xfffffffffffffff8,
   .ldr .W64 .X64 false .x5 (.Offset .x0 8),
   .ldr .W64 .X64 false .x6 (.Offset .x0 16),
   .addSubShift .W64 .ADD .x5 .x5 .x6 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x0 0),
   .addSubShift .W64 .SUB .x7 .x7 .x5 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x4 .LSL 0,
   .bCond .CC 100,
   .addSubShift .W64 .ADD .x5 .x0 .x5 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x2 0),
   .ldr .W64 .X64 false .x8 (.Offset .x2 8),
   .addSubShift .W64 .ADD .x6 .x6 .x4 .LSL 0,
   .str .X64 .x6 (.Offset .x0 16),
   .str .X64 .x4 (.Offset .x5 0),
   .moveWide .W64 .MOVZ .x6 19 0,
   .str .X64 .x6 (.Offset .x5 8),
   .str .X64 .x7 (.Offset .x5 16),
   .str .X64 .x8 (.Offset .x5 24),
   .addSubImm .W64 .SUB .x4 .x4 8 false,
   .str .X64 .xzr (.RegOffset .x5 .x4 .UXTX 0),
   .str .X64 .x3 (.Offset .x5 32),
   .addSubImm .W64 .ADD .x1 .x1 32 false,
   .addSubImm .W64 .ADD .x5 .x5 40 false,
   .moveWide .W64 .MOVZ .x2 0 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0,
   .bCond .EQ 20,
   .ldr .W32 .B8 false .x6 (.RegOffset .x1 .x2 .UXTX 0),
   .str .B8 .x6 (.RegOffset .x5 .x2 .UXTX 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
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

end Libp2p.PeerTopic.ARM64
