import Arm64.Trusted.ISA.Semantics
import Reference.StreamKill

namespace Libp2p.StreamKill.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xf9400023, 0x8b030003, 0xf9400c64, 0xf9401065, 0xf9400046, 0xf9400447, 0xf9400848, 0x8b0800e7, 0xcb0700c6, 0x8b070047, 0xf1000cbf, 0x54000181, 0x36380384, 0xd2800a0a, 0x8a0a008b, 0xf101417f, 0x54000300, 0xf10060df, 0x540002c3, 0xf9405029, 0xd280030a, 0xd28001eb, 0x1400000d, 0xb5000225, 0x36000204, 0xf940b065, 0xf1000cbf, 0x540001a1, 0xf10080df, 0x54000163, 0xf9401869, 0xf940542c, 0xf9000cec, 0xd280040a, 0xd280018b, 0x8b0a0108, 0xf9000848, 0xf90000ea, 0xf90004eb, 0xf90008e9, 0x97ffff92, 0xa8c17bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x3 24),
   .ldr .W64 .X64 false .x5 (.Offset .x3 32),
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .ldr .W64 .X64 false .x7 (.Offset .x2 8),
   .ldr .W64 .X64 false .x8 (.Offset .x2 16),
   .addSubShift .W64 .ADD .x7 .x7 .x8 .LSL 0,
   .addSubShift .W64 .SUB .x6 .x6 .x7 .LSL 0,
   .addSubShift .W64 .ADD .x7 .x2 .x7 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x5 3 false,
   .bCond .NE 48,
   .tbz .W32 false .x4 7 112,
   .moveWide .W64 .MOVZ .x10 80 0,
   .logicalShift .W64 .AND .x11 .x4 .x10 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x11 80 false,
   .bCond .EQ 96,
   .addSubImm .W64 .SUBS .xzr .x6 24 false,
   .bCond .CC 88,
   .ldr .W64 .X64 false .x9 (.Offset .x1 160),
   .moveWide .W64 .MOVZ .x10 24 0,
   .moveWide .W64 .MOVZ .x11 15 0,
   .b 52,
   .cbz .W64 true .x5 68,
   .tbz .W32 false .x4 0 64,
   .ldr .W64 .X64 false .x5 (.Offset .x3 352),
   .addSubImm .W64 .SUBS .xzr .x5 3 false,
   .bCond .NE 52,
   .addSubImm .W64 .SUBS .xzr .x6 32 false,
   .bCond .CC 44,
   .ldr .W64 .X64 false .x9 (.Offset .x3 48),
   .ldr .W64 .X64 false .x12 (.Offset .x1 168),
   .str .X64 .x12 (.Offset .x7 24),
   .moveWide .W64 .MOVZ .x10 32 0,
   .moveWide .W64 .MOVZ .x11 12 0,
   .addSubShift .W64 .ADD .x8 .x8 .x10 .LSL 0,
   .str .X64 .x8 (.Offset .x2 16),
   .str .X64 .x10 (.Offset .x7 0),
   .str .X64 .x11 (.Offset .x7 8),
   .str .X64 .x9 (.Offset .x7 16),
   .bl (-440),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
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

end Libp2p.StreamKill.ARM64
