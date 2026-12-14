import Arm64.Trusted.ISA.Semantics
import Models.NoiseOutImage
import Proofs.Baseline

namespace Libp2p.NoiseOut.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9404c03, 0xf9400024, 0xd2806005, 0xcb0300a5, 0xeb05009f, 0x54000148, 0x8b040064, 0xf9004c04, 0xf9400405, 0xf27a00bf, 0x54000041, 0xf9032c04, 0xf9000043, 0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.Offset .x0 152),
   .ldr .W64 .X64 false (.gpr 4) (.Offset .x1 0),
   .moveWide .W64 .MOVZ (.gpr 5) 768 0,
   .addSubShift .W64 .SUB (.gpr 5) (.gpr 5) (.gpr 3) .LSL 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0,
   .bCond .HI 40,
   .addSubShift .W64 .ADD (.gpr 4) (.gpr 3) (.gpr 4) .LSL 0,
   .str .X64 (.gpr 4) (.Offset .x0 152),
   .ldr .W64 .X64 false (.gpr 5) (.Offset .x0 8),
   .logicalImm .W64 .ANDS .xzr (.gpr 5) 64,
   .bCond .NE 8,
   .str .X64 (.gpr 4) (.Offset .x0 1624),
   .str .X64 (.gpr 3) (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr]

theorem linkedWords : Discv5.Baseline.arm64Image words = armImage := by
  decide +kernel

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

theorem instructionCount : instructions.length = words.length := by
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
      some ((instructions)[i.val]'(by rw [instructionCount]; exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words)[i.val] = some ((instructions)[i.val]'(by rw [instructionCount]; exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions).length by rw [instructionCount]; exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.NoiseOut.ARM64
