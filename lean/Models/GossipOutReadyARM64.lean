import Arm64.Trusted.ISA.Semantics
import Reference.GossipOutReady

namespace Libp2p.GossipOutReady.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b87bfd, 0x910003fd, 0xf9000be0, 0xf90017e1, 0xf9400822, 0xf9002fe2, 0x8b020002, 0xf9402443, 0xf9400c24, 0xaa040063, 0xf9002443, 0xf9401023, 0xb4000063, 0x9100c3e1, 0x94002742, 0xf94017e1, 0xf9400424, 0xf9400022, 0xb40003a4, 0xf90033e2, 0xf9400be0, 0x8b020000, 0x91072042, 0xd1000484, 0xf9000fe2, 0xf90013e4, 0xf9400823, 0xf9002fe3, 0xd2800023, 0xf90037e3, 0xf9400005, 0xf9400406, 0xd342fcc7, 0x8a0300e7, 0xf9003be7, 0xd343fcc7, 0x8a0300e7, 0xf9003fe7, 0x8a0600a3, 0xb4000083, 0xf9400be0, 0x9100c3e1, 0x97fffc4a, 0xf9400fe2, 0xf94013e4, 0xf94017e1, 0x17ffffe4, 0xd2800000, 0xa8c87bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 40),
   .ldr .W64 .X64 false .x2 (.Offset .x1 16),
   .str .X64 .x2 (.Offset .sp 88),
   .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x2 72),
   .ldr .W64 .X64 false .x4 (.Offset .x1 24),
   .logicalShift .W64 .ORR .x3 .x3 .x4 .LSL 0,
   .str .X64 .x3 (.Offset .x2 72),
   .ldr .W64 .X64 false .x3 (.Offset .x1 32),
   .cbz .W64 false .x3 12,
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl 40200,
   .ldr .W64 .X64 false .x1 (.Offset .sp 40),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .ldr .W64 .X64 false .x2 (.Offset .x1 0),
   .cbz .W64 false .x4 116,
   .str .X64 .x2 (.Offset .sp 96),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x0 .x0 .x2 .LSL 0,
   .addSubImm .W64 .ADD .x2 .x2 456 false,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .str .X64 .x2 (.Offset .sp 24),
   .str .X64 .x4 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 16),
   .str .X64 .x3 (.Offset .sp 88),
   .moveWide .W64 .MOVZ .x3 1 0,
   .str .X64 .x3 (.Offset .sp 104),
   .ldr .W64 .X64 false .x5 (.Offset .x0 0),
   .ldr .W64 .X64 false .x6 (.Offset .x0 8),
   .bitfield .W64 .UBFM .x7 .x6 2 63,
   .logicalShift .W64 .AND .x7 .x7 .x3 .LSL 0,
   .str .X64 .x7 (.Offset .sp 112),
   .bitfield .W64 .UBFM .x7 .x6 3 63,
   .logicalShift .W64 .AND .x7 .x7 .x3 .LSL 0,
   .str .X64 .x7 (.Offset .sp 120),
   .logicalShift .W64 .AND .x3 .x5 .x6 .LSL 0,
   .cbz .W64 false .x3 16,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-3800),
   .ldr .W64 .X64 false .x2 (.Offset .sp 24),
   .ldr .W64 .X64 false .x4 (.Offset .sp 32),
   .ldr .W64 .X64 false .x1 (.Offset .sp 40),
   .b (-112),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 128),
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

end Libp2p.GossipOutReady.ARM64
