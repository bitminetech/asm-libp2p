import Arm64.Trusted.ISA.Semantics
import Models.QuicNeedImage
import Proofs.Baseline

namespace Libp2p.QuicNeed.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400409, 0xf100053f, 0x54000061, 0xf9400000, 0x14000014, 0xf1001d3f,
   0x540000a1, 0xf9400c02, 0xd37cec42, 0x91010040, 0x1400000e, 0xf100093f,
   0x54000061, 0xd2800000, 0x1400000a, 0xf1000d3f, 0x540000e0, 0xf100113f,
   0x540000a0, 0xf100153f, 0x54000060, 0xd2808000, 0x14000002, 0xd2880000,
   0xf9000020, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 8),
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false,
   .bCond .NE 12,
   .ldr .W64 .X64 false .x0 (.Offset .x0 0),
   .b 80,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 7 false,
   .bCond .NE 20,
   .ldr .W64 .X64 false (.gpr 2) (.Offset .x0 24),
   .bitfield .W64 .UBFM (.gpr 2) (.gpr 2) 60 59,
   .addSubImm .W64 .ADD .x0 (.gpr 2) 64 false,
   .b 56,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false,
   .bCond .NE 12,
   .moveWide .W64 .MOVZ .x0 0 0,
   .b 40,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 3 false,
   .bCond .EQ 28,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false,
   .bCond .EQ 20,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 5 false,
   .bCond .EQ 12,
   .moveWide .W64 .MOVZ .x0 1024 0,
   .b 8,
   .moveWide .W64 .MOVZ .x0 16384 0,
   .str .X64 .x0 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.QuicNeed.ARM64
