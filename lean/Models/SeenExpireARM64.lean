import Arm64.Trusted.ISA.Semantics
import Reference.SeenExpire

namespace Libp2p.SeenExpire.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bd7bfd, 0x910003fd, 0xf9000be0, 0xf9000fe1, 0xf90013e2, 0xf90017e3, 0xf9400be0, 0xf9400fe1, 0xf94013e2, 0xf94017e3, 0xf9400064, 0xb4000244, 0xf9400c25, 0xf9401026, 0xcb0400a5, 0x937ffca7, 0x8a0600e7, 0x8b0700a5, 0xd2800c06, 0x9b0608a6, 0xf94014c6, 0xf9401827, 0x8b0700c6, 0xf9401427, 0xeb0700df, 0x54000088, 0xf9000425, 0x94002c59, 0x17ffffea, 0xd2800000, 0xa8c37bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .str .X64 .x2 (.Offset .sp 32),
   .str .X64 .x3 (.Offset .sp 40),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .sp 40),
   .ldr .W64 .X64 false .x4 (.Offset .x3 0),
   .cbz .W64 false .x4 72,
   .ldr .W64 .X64 false .x5 (.Offset .x1 24),
   .ldr .W64 .X64 false .x6 (.Offset .x1 32),
   .addSubShift .W64 .SUB .x5 .x5 .x4 .LSL 0,
   .bitfield .W64 .SBFM .x7 .x5 63 63,
   .logicalShift .W64 .AND .x7 .x7 .x6 .LSL 0,
   .addSubShift .W64 .ADD .x5 .x5 .x7 .LSL 0,
   .moveWide .W64 .MOVZ .x6 96 0,
   .dataProc3 .W64 .MADD .x6 .x5 .x6 .x2,
   .ldr .W64 .X64 false .x6 (.Offset .x6 40),
   .ldr .W64 .X64 false .x7 (.Offset .x1 48),
   .addSubShift .W64 .ADD .x6 .x6 .x7 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x1 40),
   .addSubShift .W64 .SUBS .xzr .x6 .x7 .LSL 0,
   .bCond .HI 16,
   .str .X64 .x5 (.Offset .x1 8),
   .bl 45412,
   .b (-88),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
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

end Libp2p.SeenExpire.ARM64
