import Arm64.Trusted.ISA.Semantics
import Reference.StreamNew

namespace Libp2p.StreamNew.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0xf9400025, 0x8b050005, 0xf942fca5, 0xd348fca5, 0xd10004a5, 0xaa0003e1, 0xf9429023, 0xf9429424, 0x8a050084, 0xa90293e3, 0xd2802e03, 0xf9001fe3, 0x9100a3e0, 0x97ffe1df, 0xf94013e2, 0xf9400043, 0xb40005a3, 0xa94107e0, 0x8b030006, 0xf9400024, 0x8b040007, 0xf9428805, 0xcb050084, 0xd283f645, 0xf2b63f65, 0xf2c00025, 0x9b057c84, 0xd3459084, 0xf90004c4, 0xf9400424, 0xf90008c4, 0xf9400824, 0xf9000cc4, 0xf94008e4, 0xf9001cc4, 0xd2a00084, 0xf90020c4, 0xf90024c4, 0x92800004, 0xf9002cc4, 0xf90030c4, 0xf9003cc4, 0xf942f8e4, 0xf90038c4, 0xf94017e5, 0xcb050063, 0xd28de9c6, 0xf2ba6f46, 0xf2c00026, 0x9b067c63, 0xd3459063, 0xf902f8e3, 0xf942fce6, 0x910004c6, 0xf902fce6, 0x91000486, 0xb40000a6, 0xd2802e06, 0x9b061484, 0x8b040004, 0xf9003c83, 0xd2800000, 0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x5 .x0 .x5 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x5 1528),
   .bitfield .W64 .UBFM .x5 .x5 8 63,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 1312),
   .ldr .W64 .X64 false .x4 (.Offset .x1 1320),
   .logicalShift .W64 .AND .x4 .x4 .x5 .LSL 0,
   .stp .W64 .x3 .x4 (.Offset .sp 40),
   .moveWide .W64 .MOVZ .x3 368 0,
   .str .X64 .x3 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x0 .sp 40 false,
   .bl (-30852),
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x2 0),
   .cbz .W64 false .x3 180,
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x6 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x7 .x0 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1296),
   .addSubShift .W64 .SUB .x4 .x4 .x5 .LSL 0,
   .moveWide .W64 .MOVZ .x5 8114 0,
   .moveWide .W64 .MOVK .x5 45563 16,
   .moveWide .W64 .MOVK .x5 1 32,
   .dataProc3 .W64 .MADD .x4 .x4 .x5 .xzr,
   .bitfield .W64 .UBFM .x4 .x4 5 36,
   .str .X64 .x4 (.Offset .x6 8),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .str .X64 .x4 (.Offset .x6 16),
   .ldr .W64 .X64 false .x4 (.Offset .x1 16),
   .str .X64 .x4 (.Offset .x6 24),
   .ldr .W64 .X64 false .x4 (.Offset .x7 16),
   .str .X64 .x4 (.Offset .x6 56),
   .moveWide .W64 .MOVZ .x4 4 16,
   .str .X64 .x4 (.Offset .x6 64),
   .str .X64 .x4 (.Offset .x6 72),
   .moveWide .W64 .MOVN .x4 0 0,
   .str .X64 .x4 (.Offset .x6 88),
   .str .X64 .x4 (.Offset .x6 96),
   .str .X64 .x4 (.Offset .x6 120),
   .ldr .W64 .X64 false .x4 (.Offset .x7 1520),
   .str .X64 .x4 (.Offset .x6 112),
   .ldr .W64 .X64 false .x5 (.Offset .sp 40),
   .addSubShift .W64 .SUB .x3 .x3 .x5 .LSL 0,
   .moveWide .W64 .MOVZ .x6 28494 0,
   .moveWide .W64 .MOVK .x6 54138 16,
   .moveWide .W64 .MOVK .x6 1 32,
   .dataProc3 .W64 .MADD .x3 .x3 .x6 .xzr,
   .bitfield .W64 .UBFM .x3 .x3 5 36,
   .str .X64 .x3 (.Offset .x7 1520),
   .ldr .W64 .X64 false .x6 (.Offset .x7 1528),
   .addSubImm .W64 .ADD .x6 .x6 1 false,
   .str .X64 .x6 (.Offset .x7 1528),
   .addSubImm .W64 .ADD .x6 .x4 1 false,
   .cbz .W64 false .x6 20,
   .moveWide .W64 .MOVZ .x6 368 0,
   .dataProc3 .W64 .MADD .x4 .x4 .x6 .x5,
   .addSubShift .W64 .ADD .x4 .x0 .x4 .LSL 0,
   .str .X64 .x3 (.Offset .x4 120),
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

end Libp2p.StreamNew.ARM64
