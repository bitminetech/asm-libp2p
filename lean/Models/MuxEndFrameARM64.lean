import Arm64.Trusted.ISA.Semantics
import Reference.MuxEndFrame

namespace Libp2p.MuxEndFrame.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xf9405823, 0x8b030003, 0x92800004, 0xf902dc64, 0xf9405c24, 0xb4000184, 0xf942e464, 0x37180124, 0x36100124, 0xf9400023, 0x8b030000, 0x91028023, 0x91000041, 0x91000062, 0x97ffba94, 0x14000002, 0x97fffc0a, 0xd2800000, 0xa8c17bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x3 (.Offset .x1 176),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0,
   .moveWide .W64 .MOVN .x4 0 0,
   .str .X64 .x4 (.Offset .x3 1464),
   .ldr .W64 .X64 false .x4 (.Offset .x1 184),
   .cbz .W64 false .x4 48,
   .ldr .W64 .X64 false .x4 (.Offset .x3 1480),
   .tbz .W32 true .x4 3 36,
   .tbz .W32 false .x4 2 36,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x0 .x0 .x3 .LSL 0,
   .addSubImm .W64 .ADD .x3 .x1 160 false,
   .addSubImm .W64 .ADD .x1 .x2 0 false,
   .addSubImm .W64 .ADD .x2 .x3 0 false,
   .bl (-71088),
   .b 8,
   .bl (-4056),
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.MuxEndFrame.ARM64
