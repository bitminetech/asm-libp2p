import Arm64.Trusted.ISA.Semantics
import Reference.OnStreamWrite

namespace Libp2p.OnStreamWrite.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0x91004021, 0x9100e3e2, 0x97ffffe6, 0xf9401fe3, 0xb4000343, 0xa94107e0, 0x8b030003, 0xf9400c64, 0xd2800505, 0xea05009f, 0x54000281, 0xf9400824, 0xf90023e4, 0xf9400c24, 0xf9403465, 0x8b0400a5, 0xf9416806, 0xeb0600bf, 0x540000c8, 0xa90293ff, 0x91008022, 0x9100a3e1, 0x94003ee2, 0xb40000e0, 0xd2800083, 0xf90027e3, 0xf9400be0, 0x9100e3e1, 0xf94013e2, 0x97fffdb7, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .x1 16 false,
   .addSubImm .W64 .ADD .x2 .sp 56 false,
   .bl (-104),
   .ldr .W64 .X64 false .x3 (.Offset .sp 56),
   .cbz .W64 false .x3 104,
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x3 24),
   .moveWide .W64 .MOVZ .x5 40 0,
   .logicalShift .W64 .ANDS .xzr .x4 .x5 .LSL 0,
   .bCond .NE 80,
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .str .X64 .x4 (.Offset .sp 64),
   .ldr .W64 .X64 false .x4 (.Offset .x1 24),
   .ldr .W64 .X64 false .x5 (.Offset .x3 104),
   .addSubShift .W64 .ADD .x5 .x5 .x4 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x0 720),
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .HI 24,
   .stp .W64 .xzr .x4 (.Offset .sp 40),
   .addSubImm .W64 .ADD .x2 .x1 32 false,
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl 64392,
   .cbz .W64 false .x0 28,
   .moveWide .W64 .MOVZ .x3 4 0,
   .str .X64 .x3 (.Offset .sp 72),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 56 false,
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .bl (-2340),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 80),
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

end Libp2p.OnStreamWrite.ARM64
