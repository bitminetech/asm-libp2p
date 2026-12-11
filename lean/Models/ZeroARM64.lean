import Arm64.Trusted.ISA.Semantics
import Models.Zero

namespace Libp2p.Zero.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400002, 0xf9400403, 0xeb03005f, 0x540002a3, 0xcb030042, 0xf9400804, 0xeb04005f,
   0x54000223, 0x8b030021, 0xf240087f, 0x540000e1, 0xf100209f, 0x540000a3,
   0xf900003f, 0x91002021, 0xd1002084, 0x17fffffb, 0xb40000a4, 0x3900003f, 0x91000421,
   0xd1000484, 0x17fffffc, 0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0,
   .bCond .CC 84,
   .addSubShift .W64 .SUB .x2 .x2 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x0 16),
   .addSubShift .W64 .SUBS .xzr .x2 .x4 .LSL 0,
   .bCond .CC 68,
   .addSubShift .W64 .ADD .x1 .x1 .x3 .LSL 0,
   .logicalImm .W64 .ANDS .xzr .x3 7,
   .bCond .NE 28,
   .addSubImm .W64 .SUBS .xzr .x4 8 false,
   .bCond .CC 20,
   .str .X64 .xzr (.Offset .x1 0),
   .addSubImm .W64 .ADD .x1 .x1 8 false,
   .addSubImm .W64 .SUB .x4 .x4 8 false,
   .b 18446744073709551596,
   .cbz .W64 false .x4 20,
   .str .B8 .xzr (.Offset .x1 0),
   .addSubImm .W64 .ADD .x1 .x1 1 false,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .b 18446744073709551600,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr]

abbrev Address := BitVec 64

abbrev Site := Fin 26

def pcAt (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (memory : Arm64.Memory) : Prop :=
  ∀ i : Site, (pcAt base i).toNat % 4 = 0 ∧ memory.canExec (pcAt base i) 4 = true ∧
    memory.read32 (pcAt base i) = words[i.val]!

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

inductive StepAt (base : Address) (i : Site) : State → State → Prop where
  | exec {s : State} (pc : s.pc = pcAt base i) (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some (instructions[i.val]'i.isLt)) :
      StepAt base i s ((program base).evalInst (instructions[i.val]'i.isLt) s)

inductive Run (base : Address) : List Site → State → State → Prop where
  | done (s : State) : Run base [] s s
  | step {i trail s t final} : StepAt base i s t → Run base trail t final →
      Run base (i :: trail) s final

end Libp2p.Zero.ARM64
