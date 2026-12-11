import Arm64.Trusted.ISA.Semantics
import Reference.PeerOther

namespace Libp2p.PeerOther.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9428803, 0xf9428c04, 0xa9401825, 0xb40001c4, 0xeb06007f, 0x54000120,
   0x8b030007, 0xb94004e8, 0x7100191f, 0x540000a1, 0xf94008e8, 0xeb05011f,
   0x54000041, 0x14000005, 0x911a4063, 0xd1000484, 0x17fffff3, 0xd2800003,
   0xf9000043, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 1296),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1304),
   .ldp .W64 false .x5 .x6 (.Offset .x1 0),
   .cbz .W64 false .x4 56,
   .addSubShift .W64 .SUBS .xzr .x3 .x6 .LSL 0,
   .bCond .EQ 36,
   .addSubShift .W64 .ADD .x7 .x0 .x3 .LSL 0,
   .ldr .W32 .W32 false .x8 (.Offset .x7 4),
   .addSubImm .W32 .SUBS .xzr .x8 6 false,
   .bCond .NE 20,
   .ldr .W64 .X64 false .x8 (.Offset .x7 16),
   .addSubShift .W64 .SUBS .xzr .x8 .x5 .LSL 0,
   .bCond .NE 8, .b 20,
   .addSubImm .W64 .ADD .x3 .x3 1680 false,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .b (-52), .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .x2 0), .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.PeerOther.ARM64
