import Arm64.Trusted.ISA.Semantics
import Reference.GSRpc
import Models.HeapFreeARM64Contract

namespace Libp2p.GSRpc.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9000be0,0xf9000fe1,0xf9400822,0x91000443,0x91000463,0xd347fc42,0xb5ffffc2,0xf9001023,0xaa0303e2,0x91000463,0xd347fc42,0xb5ffffc2,0xf9000423,0x97fffe3d,0xf9400fe1,0xf9400022,0xb40003c2,0xf9400be3,0x91006042,0x8b020062,0xf9401024,0xf102009f,0x540000c3,0xb2790085,0x39000045,0x91000442,0xd347fc84,0x17fffffa,0x39000044,0x91000442,0xf9400c24,0xd37df084,0x91000884,0x39000044,0x91000442,0xf9400824,0xf102009f,0x540000c3,0xb2790085,0x39000045,0x91000442,0xd347fc84,0x17fffffa,0x39000044,0x91000442,0xcb030042,0xf9000422,0xd2800000,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 16),
   .addSubImm .W64 .ADD .x3 .x2 1 false,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .bitfield .W64 .UBFM .x2 .x2 7 63,
   .cbz .W64 true .x2 (-8),
   .str .X64 .x3 (.Offset .x1 32),
   .logicalShift .W64 .ORR .x2 .xzr .x3 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x3 1 false,
   .bitfield .W64 .UBFM .x2 .x2 7 63,
   .cbz .W64 true .x2 (-8),
   .str .X64 .x3 (.Offset .x1 8),
   .bl (-1804),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x2 (.Offset .x1 0),
   .cbz .W64 false .x2 (120),
   .ldr .W64 .X64 false .x3 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x2 .x2 24 false,
   .addSubShift .W64 .ADD .x2 .x3 .x2 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x1 32),
   .addSubImm .W64 .SUBS .xzr .x4 128 false,
   .bCond .CC 24,
   .logicalImm .W64 .ORR .x5 .x4 128,
   .str .B8 .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .bitfield .W64 .UBFM .x4 .x4 7 63,
   .b (-24),
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 24),
   .bitfield .W64 .UBFM .x4 .x4 61 60,
   .addSubImm .W64 .ADD .x4 .x4 2 false,
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .addSubImm .W64 .SUBS .xzr .x4 128 false,
   .bCond .CC 24,
   .logicalImm .W64 .ORR .x5 .x4 128,
   .str .B8 .x5 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .bitfield .W64 .UBFM .x4 .x4 7 63,
   .b (-24),
   .str .B8 .x4 (.Offset .x2 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .addSubShift .W64 .SUB .x2 .x2 .x3 .LSL 0,
   .str .X64 .x2 (.Offset .x1 8),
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

end Libp2p.GSRpc.ARM64
