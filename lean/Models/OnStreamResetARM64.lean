import Arm64.Trusted.ISA.Semantics
import Reference.OnStreamReset
import Models.HeapFreeARM64Contract

namespace Libp2p.OnStreamReset.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9400824,0x2a0403e5,0xf9429406,0xeb0600bf,0x54000262,0xd2802e06,0xf9429008,0x9b0620a5,0x8b050003,0xf9400066,0xd360fc84,0x6b0400df,0x54000161,0xd360fcc6,0xb4000126,0xf9401067,0xf1000cff,0x540000c1,0xf9400c67,0x36380087,0xf9000be5,0x910043e1,0x9400005c,0xd2800000,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .logicalShift .W32 .ORR .x5 .xzr .x4 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x0 1320),
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .CS 76,
   .moveWide .W64 .MOVZ .x6 368 0,
   .ldr .W64 .X64 false .x8 (.Offset .x0 1312),
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .x8,
   .addSubShift .W64 .ADD .x3 .x0 .x5 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x3 0),
   .bitfield .W64 .UBFM .x4 .x4 32 63,
   .addSubShift .W32 .SUBS .xzr .x6 .x4 .LSL 0,
   .bCond .NE 44,
   .bitfield .W64 .UBFM .x6 .x6 32 63,
   .cbz .W64 false .x6 36,
   .ldr .W64 .X64 false .x7 (.Offset .x3 32),
   .addSubImm .W64 .SUBS .xzr .x7 3 false,
   .bCond .NE 24,
   .ldr .W64 .X64 false .x7 (.Offset .x3 24),
   .tbz .W32 false .x7 7 16,
   .str .X64 .x5 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 16 false,
   .bl 368,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32),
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

end Libp2p.OnStreamReset.ARM64
