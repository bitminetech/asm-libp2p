import Arm64.Trusted.ISA.Semantics
import Reference.ByteEquality
import Models.CopyARM64Trace

namespace Libp2p.ByteEquality.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9401404, 0xeb05009f, 0x54000403, 0xcb050084, 0xf9401006, 0xeb06009f,
   0x54000383, 0x8b050021, 0xa9411404, 0xeb05009f, 0x54000303, 0xcb050084,
   0xeb06009f, 0x540002a3, 0x8b050042, 0xaa1f03e7, 0xaa1f03e8, 0xaa1f03e9,
   0xb40000e6, 0x38401428, 0x38401449, 0x4a090108, 0x2a0800e7, 0xd10004c6,
   0x17fffffa, 0xf10000ff, 0x9a9f17e7, 0xf9000067, 0xaa1f03e7, 0xaa1f03e8,
   0xaa1f03e9, 0xeb1f03ff, 0xaa1f03e0, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

abbrev x5 : Reg := .gpr 5
abbrev x6 : Reg := .gpr 6
abbrev x7 : Reg := .gpr 7
abbrev x8 : Reg := .gpr 8
abbrev x9 : Reg := .gpr 9

def clear (r : Reg) : Instr := .logicalShift .W64 .ORR r .xzr .xzr .LSL 0

def instructions : List Instr :=
  [.ldp .W64 false .x4 x5 (.Offset .x0 0),
   .addSubShift .W64 .SUBS .xzr .x4 x5 .LSL 0,
   .bCond .CC 128,
   .addSubShift .W64 .SUB .x4 .x4 x5 .LSL 0,
   .ldr .W64 .X64 false x6 (.Offset .x0 32),
   .addSubShift .W64 .SUBS .xzr .x4 x6 .LSL 0,
   .bCond .CC 112,
   .addSubShift .W64 .ADD .x1 .x1 x5 .LSL 0,
   .ldp .W64 false .x4 x5 (.Offset .x0 16),
   .addSubShift .W64 .SUBS .xzr .x4 x5 .LSL 0,
   .bCond .CC 96,
   .addSubShift .W64 .SUB .x4 .x4 x5 .LSL 0,
   .addSubShift .W64 .SUBS .xzr .x4 x6 .LSL 0,
   .bCond .CC 84,
   .addSubShift .W64 .ADD .x2 .x2 x5 .LSL 0,
   clear x7, clear x8, clear x9,
   .cbz .W64 false x6 28,
   .ldr .W32 .B8 false x8 (.PostIndex .x1 1),
   .ldr .W32 .B8 false x9 (.PostIndex .x2 1),
   .logicalShift .W32 .EOR x8 x8 x9 .LSL 0,
   .logicalShift .W32 .ORR x7 x7 x8 .LSL 0,
   .addSubImm .W64 .SUB x6 x6 1 false,
   .b 18446744073709551592,
   .addSubImm .W64 .SUBS .xzr x7 0 false,
   .condSelect .W64 .CSINC x7 .xzr .xzr .NE,
   .str .X64 x7 (.Offset .x3 0),
   clear x7, clear x8, clear x9,
   .addSubShift .W64 .SUBS .xzr .xzr .xzr .LSL 0,
   clear .x0, .ret .lr, .moveWide .W64 .MOVZ .x0 1 0, .ret .lr]

abbrev Address := BitVec 64
abbrev Site := Fin 36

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

abbrev DataAccess := Libp2p.Copy.ARM64.DataAccess
abbrev Event := Address × List DataAccess

def accessAt (s : State) (site : Site) : List DataAccess :=
  match instructions[site.val] with
  | .ldp .W64 _ _ _ (.Offset reg offset) =>
      let address := s.readReg64 reg + offset
      [⟨address, 8, false⟩, ⟨address + 8, 8, false⟩]
  | .ldr _ size _ _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, false⟩]
  | .ldr _ size _ _ (.PostIndex reg _) => [⟨s.readReg64 reg, size.bytes, false⟩]
  | .str size _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, true⟩]
  | _ => []

inductive Run (base : Address) : List Site → List Event → State → State → Prop where
  | done (s : State) : Run base [] [] s s
  | step {i trail events s t final} : StepAt base i s t → Run base trail events t final →
      Run base (i :: trail) ((s.pc, accessAt s i) :: events) s final

end Libp2p.ByteEquality.ARM64
