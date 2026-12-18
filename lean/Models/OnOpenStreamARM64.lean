import Requirements.PeerARM64Equal
import Arm64.Trusted.ISA.Semantics
import Reference.OnOpenStream

namespace Libp2p.OnOpenStream.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b87bfd, 0x910003fd, 0xf9000be0, 0xf9000fe1, 0xf90013e2, 0xd28000c3, 0xf90017e3, 0x91004021, 0x910123e2, 0x97ffa233, 0xf94027e4, 0xb4000724, 0xf9400be0, 0x8b000084, 0xf9400485, 0xd280d206, 0x9b067ca5, 0xf9428804, 0x8b050084, 0xf9001be4, 0x8b000084, 0xf9400085, 0xd360fca5, 0xf10018bf, 0x54000581, 0xd2800083, 0xf90017e3, 0xf9400fe1, 0xf9401025, 0xf90023e5, 0xd2801106, 0x9b067ca5, 0xf9002be5, 0x910143e1, 0x9100e3e2, 0x97ffff39, 0xf9401fe2, 0xb40003e2, 0xf9400be0, 0x8b000042, 0xf9400fe1, 0x9100a021, 0xf9402be5, 0xf9002fe5, 0xf9003be5, 0xd2800003, 0xf90027e3, 0xf90033e3, 0xf90037e3, 0x910123e0, 0x97ff9fd2, 0xf9401be4, 0xf90027e4, 0xd2800063, 0xf9002be3, 0xf9400fe1, 0xf9400c23, 0xf9002fe3, 0xf9401fe4, 0xf90033e4, 0xf94023e4, 0xf90037e4, 0xf9400be0, 0x910123e1, 0x9101c3e2, 0x940006bf, 0xf9403be3, 0xb5000283, 0xd2800403, 0xf90027e3, 0xd2800183, 0xf9002be3, 0xf94013e0, 0x910123e1, 0x97ffa176, 0xb5000180, 0xf94013e4, 0xf9400485, 0xf9400886, 0x8b050084, 0x8b060084, 0xd1008084, 0xf9400fe1, 0xf9400c23, 0xf9000883, 0xf94017e3, 0xf9000c83, 0xd2800000, 0xa8c87bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .str .X64 .x1 (.Offset .sp 24),
   .str .X64 .x2 (.Offset .sp 32),
   .moveWide .W64 .MOVZ .x3 6 0,
   .str .X64 .x3 (.Offset .sp 40),
   .addSubImm .W64 .ADD .x1 .x1 16 false,
   .addSubImm .W64 .ADD .x2 .sp 72 false,
   .bl (-96052),
   .ldr .W64 .X64 false .x4 (.Offset .sp 72),
   .cbz .W64 false .x4 228,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 8),
   .moveWide .W64 .MOVZ .x6 1680 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr,
   .ldr .W64 .X64 false .x4 (.Offset .x0 1296),
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .str .X64 .x4 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 0),
   .bitfield .W64 .UBFM .x5 .x5 32 63,
   .addSubImm .W64 .SUBS .xzr .x5 6 false,
   .bCond .NE 176,
   .moveWide .W64 .MOVZ .x3 4 0,
   .str .X64 .x3 (.Offset .sp 40),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x5 (.Offset .x1 32),
   .str .X64 .x5 (.Offset .sp 64),
   .moveWide .W64 .MOVZ .x6 136 0,
   .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr,
   .str .X64 .x5 (.Offset .sp 80),
   .addSubImm .W64 .ADD .x1 .sp 80 false,
   .addSubImm .W64 .ADD .x2 .sp 56 false,
   .bl (-796),
   .ldr .W64 .X64 false .x2 (.Offset .sp 56),
   .cbz .W64 false .x2 124,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x2 .x2 .x0 .LSL 0,
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x1 .x1 40 false,
   .ldr .W64 .X64 false .x5 (.Offset .sp 80),
   .str .X64 .x5 (.Offset .sp 88),
   .str .X64 .x5 (.Offset .sp 112),
   .moveWide .W64 .MOVZ .x3 0 0,
   .str .X64 .x3 (.Offset .sp 72),
   .str .X64 .x3 (.Offset .sp 96),
   .str .X64 .x3 (.Offset .sp 104),
   .addSubImm .W64 .ADD .x0 .sp 72 false,
   .bl (-98488),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .str .X64 .x4 (.Offset .sp 72),
   .moveWide .W64 .MOVZ .x3 3 0,
   .str .X64 .x3 (.Offset .sp 80),
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .x1 24),
   .str .X64 .x3 (.Offset .sp 88),
   .ldr .W64 .X64 false .x4 (.Offset .sp 56),
   .str .X64 .x4 (.Offset .sp 96),
   .ldr .W64 .X64 false .x4 (.Offset .sp 64),
   .str .X64 .x4 (.Offset .sp 104),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 72 false,
   .addSubImm .W64 .ADD .x2 .sp 112 false,
   .bl 6908,
   .ldr .W64 .X64 false .x3 (.Offset .sp 112),
   .cbz .W64 true .x3 80,
   .moveWide .W64 .MOVZ .x3 32 0,
   .str .X64 .x3 (.Offset .sp 72),
   .moveWide .W64 .MOVZ .x3 12 0,
   .str .X64 .x3 (.Offset .sp 80),
   .ldr .W64 .X64 false .x0 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .sp 72 false,
   .bl (-96808),
   .cbz .W64 true .x0 48,
   .ldr .W64 .X64 false .x4 (.Offset .sp 32),
   .ldr .W64 .X64 false .x5 (.Offset .x4 8),
   .ldr .W64 .X64 false .x6 (.Offset .x4 16),
   .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0,
   .addSubShift .W64 .ADD .x4 .x4 .x6 .LSL 0,
   .addSubImm .W64 .SUB .x4 .x4 32 false,
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .x1 24),
   .str .X64 .x3 (.Offset .x4 16),
   .ldr .W64 .X64 false .x3 (.Offset .sp 40),
   .str .X64 .x3 (.Offset .x4 24),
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

@[reducible] def peerPlacement : Peer.ARM64.Placement := ⟨-0xd0, by decide +kernel⟩

end Libp2p.OnOpenStream.ARM64
