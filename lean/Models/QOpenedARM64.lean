import Requirements.StreamARM64Equal
import Arm64.Trusted.ISA.Semantics
import Reference.QOpened

namespace Libp2p.QOpened.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b87bfd, 0x910003fd, 0xaa0003e3, 0xaa0103e0, 0xaa0303e1, 0xf9000be0, 0xf9000fe1, 0xf90013e2, 0xf9400824, 0xf90017e4, 0xf9401023, 0xb4000423, 0xf9001fe3, 0x9100e3e1, 0x9100c3e2, 0x97ffb3c5, 0xf9401be4, 0xb4000624, 0xf9400be0, 0x8b000084, 0xf9400883, 0xb50005a3, 0xf9400485, 0xd280d206, 0x9b067ca5, 0xf9428804, 0x8b050084, 0x8b000084, 0xf9400485, 0x927600a5, 0xb4000485, 0xf9434085, 0xf9400fe1, 0xf9400c26, 0xeb0600bf, 0x540003e1, 0xf94017e4, 0xb50004a4, 0xd2800083, 0xf90023e3, 0x9100c3e1, 0xf94013e2, 0x97ffd4d2, 0x14000022, 0x91006021, 0x910123e2, 0x97fffe02, 0xf94027e4, 0xb4000244, 0xf9400be0, 0x8b000084, 0xf9400085, 0xd360fca5, 0xf10018bf, 0x54000181, 0xf94017e4, 0xb40002a4, 0xf9002be4, 0xd2800003, 0xf9002fe3, 0x910123e1, 0x9100c3e2, 0x97ffd1da, 0xf9401be4, 0xb4000044, 0x14000009, 0xf94017e4, 0xb4000144, 0xf9400be0, 0xf942f004, 0x8b040000, 0x9100a3e1, 0x97fffd98, 0x14000004, 0xf9400be0, 0x9100a3e1, 0x97fffe2c, 0xd2800000, 0xa8c87bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .logicalShift .W64 .ORR .x3 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x3 .LSL 0,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .str .X64 .x4 (.Offset .sp 40),
   .ldr .W64 .X64 false .x3 (.Offset .x1 32),
   .cbz .W64 false .x3 132,
   .str .X64 .x3 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 56 false,
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-78060),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .cbz .W64 false .x4 196,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x4 16),
   .cbz .W64 true .x3 180,
   .ldr .W64 .X64 false .x5 (.Offset .x4 8),
   .moveWide .W64 .MOVZ .x6 1680 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1296),
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 8),
   .logicalImm .W64 .AND .x5 .x5 1024,
   .cbz .W64 false .x5 144,
   .ldr .W64 .X64 false .x5 (.Offset .x4 1664),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x6 (.Offset .x1 24),
   .addSubShift .W64 .SUBS .xzr .x5 .x6 .LSL 0,
   .bCond .NE 124,
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .cbz .W64 true .x4 148,
   .moveWide .W64 .MOVZ .x3 4 0,
   .str .X64 .x3 (.Offset .sp 64),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .bl (-44216),
   .b 136,
   .addSubImm .W64 .ADD .x1 .x1 24 false,
   .addSubImm .W64 .ADD .x2 .sp 72 false,
   .bl (-2040),
   .ldr .W64 .X64 false .x4 (.Offset .sp 72),
   .cbz .W64 false .x4 72,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 0),
   .bitfield .W64 .UBFM .x5 .x5 32 63,
   .addSubImm .W64 .SUBS .xzr .x5 6 false,
   .bCond .NE 48,
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .cbz .W64 false .x4 84,
   .str .X64 .x4 (.Offset .sp 80),
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .sp 88),
   .addSubImm .W64 .ADD .x1 .sp 72 false,
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-47256),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .cbz .W64 false .x4 8,
   .b 36,
   .ldr .W64 .X64 false .x4 (.Offset .sp 40),
   .cbz .W64 false .x4 40,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1504),
   .addSubShift .W64 .ADD .x0 .x0 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-2464),
   .b 16,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-1872),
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

@[reducible] def streamPlacement : Stream.ARM64.Placement := ⟨-144, by decide +kernel⟩

end Libp2p.QOpened.ARM64
