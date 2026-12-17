import Arm64.Trusted.ISA.Semantics
import Reference.QuicStreamReset

namespace Libp2p.QuicStreamReset.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xf9429403, 0xf9405c24, 0xeb03009f, 0x54000382, 0xf9406024, 0xeb03009f, 0x54000322, 0xf9406424, 0xb40002e4, 0xf9406824, 0xf9405825, 0xeb05009f, 0x54000261, 0xf942f006, 0x8b060006, 0xf94000c7, 0xf94008c8, 0xcb0800e7, 0xf100e0ff, 0x54000163, 0x8b0800c9, 0x91006129, 0x91008108, 0xf90008c8, 0xd280040a, 0xf900012a, 0xd28000ca, 0xf900052a, 0xf9000925, 0xf9000d3f, 0x97fffb80, 0xd2800000, 0xa8c17bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x3 (.Offset .x0 1320),
   .ldr .W64 .X64 false .x4 (.Offset .x1 184),
   .addSubShift .W64 .SUBS .xzr .x4 .x3 .LSL 0,
   .bCond .CS 112,
   .ldr .W64 .X64 false .x4 (.Offset .x1 192),
   .addSubShift .W64 .SUBS .xzr .x4 .x3 .LSL 0,
   .bCond .CS 100,
   .ldr .W64 .X64 false .x4 (.Offset .x1 200),
   .cbz .W64 false .x4 92,
   .ldr .W64 .X64 false .x4 (.Offset .x1 208),
   .ldr .W64 .X64 false .x5 (.Offset .x1 176),
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .NE 76,
   .ldr .W64 .X64 false .x6 (.Offset .x0 1504),
   .addSubShift .W64 .ADD .x6 .x0 .x6 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x6 0),
   .ldr .W64 .X64 false .x8 (.Offset .x6 16),
   .addSubShift .W64 .SUB .x7 .x7 .x8 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x7 56 false,
   .bCond .CC 44,
   .addSubShift .W64 .ADD .x9 .x6 .x8 .LSL 0,
   .addSubImm .W64 .ADD .x9 .x9 24 false,
   .addSubImm .W64 .ADD .x8 .x8 32 false,
   .str .X64 .x8 (.Offset .x6 16),
   .moveWide .W64 .MOVZ .x10 32 0,
   .str .X64 .x10 (.Offset .x9 0),
   .moveWide .W64 .MOVZ .x10 6 0,
   .str .X64 .x10 (.Offset .x9 8),
   .str .X64 .x5 (.Offset .x9 16),
   .str .X64 .xzr (.Offset .x9 24),
   .bl (-4608),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
   .ret .lr]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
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

end Libp2p.QuicStreamReset.ARM64
