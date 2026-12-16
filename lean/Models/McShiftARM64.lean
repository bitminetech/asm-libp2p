import Arm64.Trusted.ISA.Semantics
import Reference.McShift

namespace Libp2p.McShift.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xf9000be0, 0xf9400be0, 0xf9430804, 0xb4000364, 0xf9430405, 0xf942bc06, 0xcb0400a5, 0x937ffca7, 0x8a0600e7, 0x8b0700a5, 0xf942c403, 0xf942b802, 0x9b0308a2, 0x8b020004, 0xf9402087, 0xf9419401, 0x8b0100e7, 0xf9431001, 0xeb0100ff, 0x54000168, 0xf9401887, 0x8b0600c6, 0xf9000fe7, 0xf90013e6, 0xf90017e5, 0xf9001be3, 0xf9001fe2, 0x910063e1, 0x97ffd3aa, 0x17ffffe4, 0xd2800000, 0xa8c47bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .x0 1552),
   .cbz .W64 false .x4 108,
   .ldr .W64 .X64 false .x5 (.Offset .x0 1544),
   .ldr .W64 .X64 false .x6 (.Offset .x0 1400),
   .addSubShift .W64 .SUB .x5 .x5 .x4 .LSL 0,
   .bitfield .W64 .SBFM .x7 .x5 63 63,
   .logicalShift .W64 .AND .x7 .x7 .x6 .LSL 0,
   .addSubShift .W64 .ADD .x5 .x5 .x7 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x0 1416),
   .ldr .W64 .X64 false .x2 (.Offset .x0 1392),
   .dataProc3 .W64 .MADD .x2 .x5 .x3 .x2,
   .addSubShift .W64 .ADD .x4 .x0 .x2 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x4 64),
   .ldr .W64 .X64 false .x1 (.Offset .x0 808),
   .addSubShift .W64 .ADD .x7 .x7 .x1 .LSL 0,
   .ldr .W64 .X64 false .x1 (.Offset .x0 1568),
   .addSubShift .W64 .SUBS .xzr .x7 .x1 .LSL 0,
   .bCond .HI 44,
   .ldr .W64 .X64 false .x7 (.Offset .x4 48),
   .addSubShift .W64 .ADD .x6 .x6 .x6 .LSL 0,
   .str .X64 .x7 (.Offset .sp 24),
   .str .X64 .x6 (.Offset .sp 32),
   .str .X64 .x5 (.Offset .sp 40),
   .str .X64 .x3 (.Offset .sp 48),
   .str .X64 .x2 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 24 false,
   .bl (-45400),
   .b (-112),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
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

end Libp2p.McShift.ARM64
