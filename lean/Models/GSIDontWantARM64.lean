import Arm64.Trusted.ISA.Semantics
import Reference.GSIDontWant

namespace Libp2p.GSIDontWant.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf9424805, 0xb4000645, 0xf9400026, 0xeb0500df, 0x540005e3, 0xf9429c02, 0xf9429803, 0xf9400824, 0xb4000562, 0xf9400425, 0xeb05007f, 0x54000460, 0x8b030006, 0xf94000c5, 0xd360fca5, 0xf10004bf, 0x540003c1, 0xf94024c7, 0xd2800148, 0x8a0800e5, 0xf10028bf, 0x54000321, 0xf94028c5, 0x910004a5, 0xb40002c5, 0x8b040006, 0xf94000c6, 0x924004c5, 0xf1000cbf, 0x54000221, 0xd342fce7, 0x8a0700c5, 0xf9401026, 0x8a0600a5, 0xb5000185, 0xf90013e2, 0xf90017e3, 0xf9001be4, 0x9100c021, 0xf9001423, 0x97ffbfb5, 0xf9400be0, 0xf9400fe1, 0xf94013e2, 0xf94017e3, 0xf9401be4, 0xf9400c25, 0x8b050084, 0x9102e063, 0xd1000442, 0x17ffffd6, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x5 (.Offset .x0 1168),
   .cbz .W64 false .x5 200,
   .ldr .W64 .X64 false .x6 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0,
   .bCond .CC 188,
   .ldr .W64 .X64 false .x2 (.Offset .x0 1336),
   .ldr .W64 .X64 false .x3 (.Offset .x0 1328),
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .cbz .W64 false .x2 172,
   .ldr .W64 .X64 false .x5 (.Offset .x1 8),
   .addSubShift .W64 .SUBS .xzr .x3 .x5 .LSL 0,
   .bCond .EQ 140,
   .addSubShift .W64 .ADD .x6 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x6 0),
   .bitfield .W64 .UBFM .x5 .x5 32 63,
   .addSubImm .W64 .SUBS .xzr .x5 1 false,
   .bCond .NE 120,
   .ldr .W64 .X64 false .x7 (.Offset .x6 72),
   .moveWide .W64 .MOVZ .x8 10 0,
   .logicalShift .W64 .AND .x5 .x7 .x8 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x5 10 false,
   .bCond .NE 100,
   .ldr .W64 .X64 false .x5 (.Offset .x6 80),
   .addSubImm .W64 .ADD .x5 .x5 1 false,
   .cbz .W64 false .x5 88,
   .addSubShift .W64 .ADD .x6 .x0 .x4 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x6 0),
   .logicalImm .W64 .AND .x5 .x6 3,
   .addSubImm .W64 .SUBS .xzr .x5 3 false,
   .bCond .NE 68,
   .bitfield .W64 .UBFM .x7 .x7 2 63,
   .logicalShift .W64 .AND .x5 .x6 .x7 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x1 32),
   .logicalShift .W64 .AND .x5 .x5 .x6 .LSL 0,
   .cbz .W64 true .x5 48,
   .str .X64 .x2 (.Offset .sp 32),
   .str .X64 .x3 (.Offset .sp 40),
   .str .X64 .x4 (.Offset .sp 48),
   .addSubImm .W64 .ADD .x1 .x1 48 false,
   .str .X64 .x3 (.Offset .x1 40),
   .bl (-65836),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .sp 40),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .ldr .W64 .X64 false .x5 (.Offset .x1 24),
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x3 184 false,
   .addSubImm .W64 .SUB .x2 .x2 1 false,
   .b (-168),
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

end Libp2p.GSIDontWant.ARM64
