import Arm64.Trusted.ISA.Semantics
import Reference.GossipPeerUp

namespace Libp2p.GossipPeerUp.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b97bfd, 0x910003fd, 0xf9000be0, 0xf9000fe1, 0xf9400025, 0xd2801706, 0x9b067ca5, 0xf9429804, 0x8b050084, 0xf90013e4, 0x8b000084, 0xd2800003, 0xf9005483, 0xf9005883, 0x9100c3e2, 0x97fffc31, 0xf9400be1, 0xf9424c25, 0xd2800606, 0x9b067ca5, 0xf9001fe5, 0xd2800003, 0xf90023e3, 0xf90027e5, 0xf9401be4, 0x8b040021, 0x9100e3e0, 0x97ffc981, 0xf9400be0, 0xf94013e4, 0x8b000084, 0xf9400485, 0xd280d206, 0x9b067ca5, 0xf9428804, 0x8b050084, 0xf9001be4, 0xd2800043, 0xf9001fe3, 0xd2800003, 0xf90023e3, 0xf90027e3, 0xf9424404, 0xf9425c05, 0x8b050084, 0xd2800023, 0x8b030084, 0xf9002be4, 0x9100c3e1, 0x910163e2, 0x94003036, 0xf9402fe3, 0xb4000143, 0xf9400be0, 0x910163e1, 0x910183e2, 0x97ffe970, 0xf9400be0, 0xf94013e4, 0x8b000084, 0xf94033e3, 0xf9002883, 0xd2800000, 0xa8c77bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-112)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x6 184 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1328),
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .str .X64 .x4 (.Offset .sp 32),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .x4 168),
   .str .X64 .x3 (.Offset .x4 176),
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-3900),
   .ldr .W64 .X64 false .x1 (.Offset .sp 16),
   .ldr .W64 .X64 false .x5 (.Offset .x1 1176),
   .moveWide .W64 .MOVZ .x6 48 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr,
   .str .X64 .x5 (.Offset .sp 56),
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .sp 64),
   .str .X64 .x5 (.Offset .sp 72),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x1 .x1 .x4 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 56 false,
   .bl (-55804),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .sp 32),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 8),
   .moveWide .W64 .MOVZ .x6 1680 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1296),
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .str .X64 .x4 (.Offset .sp 48),
   .moveWide .W64 .MOVZ .x3 2 0,
   .str .X64 .x3 (.Offset .sp 56),
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .sp 64),
   .str .X64 .x3 (.Offset .sp 72),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1160),
   .ldr .W64 .X64 false .x5 (.Offset .x0 1208),
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .moveWide .W64 .MOVZ .x3 1 0,
   .addSubShift .W64 .ADD .x4 .x4 .x3 .LSL 0,
   .str .X64 .x4 (.Offset .sp 80),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .addSubImm .W64 .ADD .x2 .sp 88 false,
   .bl 49368,
   .ldr .W64 .X64 false .x3 (.Offset .sp 88),
   .cbz .W64 false .x3 40,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 88 false,
   .addSubImm .W64 .ADD .x2 .sp 96 false,
   .bl (-23104),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .sp 32),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .sp 96),
   .str .X64 .x3 (.Offset .x4 80),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 112),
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

end Libp2p.GossipPeerUp.ARM64
