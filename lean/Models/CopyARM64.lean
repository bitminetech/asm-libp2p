import Arm64.Trusted.ISA.Semantics
import Models.Copy

namespace Libp2p.Copy.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9401403, 0xf9401004, 0xf9400807, 0xeb0400ff, 0x540004c3, 0xcb0400e7, 0xeb0300ff,
   0x54000463, 0xf9400c05, 0xf9400407, 0xf9400006, 0xb4000166, 0xf10004df, 0x540003e1,
   0xb50003c7, 0xeb05009f, 0x54000089, 0xcb050088, 0xeb03011f, 0x54000323, 0xaa0203e1,
   0xf9400807, 0xeb0500ff, 0x54000263, 0xcb0500e7, 0xeb0300ff, 0x54000203, 0x8b050021,
   0x8b040042, 0xf100207f, 0x540000a3, 0xf8408424, 0xf8008444, 0xd1002063, 0x17fffffb,
   0xb40000a3, 0x38401424, 0x38001444, 0xd1000463, 0x17fffffc, 0xd2800000, 0xd65f03c0,
   0xd2800020, 0xd65f03c0, 0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 40),
   .ldr .W64 .X64 false .x4 (.Offset .x0 32),
   .ldr .W64 .X64 false .x7 (.Offset .x0 16),
   .addSubShift .W64 .SUBS .xzr .x7 .x4 .LSL 0,
   .bCond .CC 152,
   .addSubShift .W64 .SUB .x7 .x7 .x4 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x3 .LSL 0,
   .bCond .CC 140,
   .ldr .W64 .X64 false .x5 (.Offset .x0 24),
   .ldr .W64 .X64 false .x7 (.Offset .x0 8),
   .ldr .W64 .X64 false .x6 (.Offset .x0 0),
   .cbz .W64 false .x6 44,
   .addSubImm .W64 .SUBS .xzr .x6 1 false,
   .bCond .NE 124,
   .cbz .W64 true .x7 120,
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0,
   .bCond .LS 16,
   .addSubShift .W64 .SUB .x8 .x4 .x5 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x8 .x3 .LSL 0,
   .bCond .CC 100,
   .logicalShift .W64 .ORR .x1 .xzr .x2 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x0 16),
   .addSubShift .W64 .SUBS .xzr .x7 .x5 .LSL 0,
   .bCond .CC 76,
   .addSubShift .W64 .SUB .x7 .x7 .x5 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x3 .LSL 0,
   .bCond .CC 64,
   .addSubShift .W64 .ADD .x1 .x1 .x5 .LSL 0,
   .addSubShift .W64 .ADD .x2 .x2 .x4 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x3 8 false,
   .bCond .CC 20,
   .ldr .W64 .X64 false .x4 (.PostIndex .x1 8),
   .str .X64 .x4 (.PostIndex .x2 8),
   .addSubImm .W64 .SUB .x3 .x3 8 false,
   .b 18446744073709551596,
   .cbz .W64 false .x3 20,
   .ldr .W32 .B8 false .x4 (.PostIndex .x1 1),
   .str .B8 .x4 (.PostIndex .x2 1),
   .addSubImm .W64 .SUB .x3 .x3 1 false,
   .b 18446744073709551600,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 2 0,
   .ret .lr]

def program (base : BitVec 64) : Program := Program.ofWords base words

def ImageLoaded (base : BitVec 64) (memory : Arm64.Memory) : Prop :=
  ∀ index : Fin 46,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[index.val]!

theorem image_decode : words.map decode = instructions.map some := by
  decide +kernel

/-- An instruction fetch from a known site of the resident leaf. -/
inductive StepAt (p : Program) (base : BitVec 64) (index : Fin 46) : State → State → Prop where
  | exec {s : State}
      (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
      (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some (instructions[index.val]'index.isLt)) :
      StepAt p base index s (p.evalInst (instructions[index.val]'index.isLt) s)

inductive Run (p : Program) (base : BitVec 64) : List (Fin 46) → State → State → Prop where
  | refl (s : State) : Run p base [] s s
  | step {i trail s t final} : StepAt p base i s t → Run p base trail t final →
      Run p base (i :: trail) s final

end Libp2p.Copy.ARM64
