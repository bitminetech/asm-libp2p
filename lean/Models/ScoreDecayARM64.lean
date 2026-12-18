import Requirements.DecayARM64Equal
import Arm64.Trusted.ISA.Semantics
import Reference.ScoreDecay

namespace Libp2p.ScoreDecay.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xaa0003e3, 0xf9429864, 0x8b040064, 0xf9429c65, 0xf942a868, 0x8b080068, 0xb40005c5, 0xf9400089, 0xd360fd29, 0xb40004a9, 0xf942a066, 0x8b060066, 0xf942a467, 0xb4000387, 0xf94000c9, 0xb40002c9, 0xf94004c9, 0x927f0129, 0xb4000269, 0xf941cc69, 0xb4000229, 0x91006100, 0x9105a0c1, 0x910f4062, 0x97ffffda, 0x91008100, 0x910600c1, 0x910f4062, 0x97ffffd6, 0x9100a100, 0x9106c0c1, 0x910f4062, 0x97ffffd2, 0x9100c100, 0x910700c1, 0x910f4062, 0x97ffffce, 0x910720c6, 0x91010108, 0xd10004e7, 0x17ffffe5, 0x91020080, 0x91102061, 0x910f4062, 0x97ffffc6, 0x14000004, 0xf942a469, 0xd37ae529, 0x8b090108, 0x9102e084, 0xd10004a5, 0x17ffffd3, 0xd2800000, 0xa8c17bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .logicalShift .W64 .ORR .x3 .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x3 1328),
   .addSubShift .W64 .ADD .x4 .x3 .x4 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x3 1336),
   .ldr .W64 .X64 false .x8 (.Offset .x3 1360),
   .addSubShift .W64 .ADD .x8 .x3 .x8 .LSL 0,
   .cbz .W64 false .x5 184,
   .ldr .W64 .X64 false .x9 (.Offset .x4 0),
   .bitfield .W64 .UBFM .x9 .x9 32 63,
   .cbz .W64 false .x9 148,
   .ldr .W64 .X64 false .x6 (.Offset .x3 1344),
   .addSubShift .W64 .ADD .x6 .x3 .x6 .LSL 0,
   .ldr .W64 .X64 false .x7 (.Offset .x3 1352),
   .cbz .W64 false .x7 112,
   .ldr .W64 .X64 false .x9 (.Offset .x6 0),
   .cbz .W64 false .x9 88,
   .ldr .W64 .X64 false .x9 (.Offset .x6 8),
   .logicalImm .W64 .AND .x9 .x9 2,
   .cbz .W64 false .x9 76,
   .ldr .W64 .X64 false .x9 (.Offset .x3 920),
   .cbz .W64 false .x9 68,
   .addSubImm .W64 .ADD .x0 .x8 24 false,
   .addSubImm .W64 .ADD .x1 .x6 360 false,
   .addSubImm .W64 .ADD .x2 .x3 976 false,
   .bl (-152),
   .addSubImm .W64 .ADD .x0 .x8 32 false,
   .addSubImm .W64 .ADD .x1 .x6 384 false,
   .addSubImm .W64 .ADD .x2 .x3 976 false,
   .bl (-168),
   .addSubImm .W64 .ADD .x0 .x8 40 false,
   .addSubImm .W64 .ADD .x1 .x6 432 false,
   .addSubImm .W64 .ADD .x2 .x3 976 false,
   .bl (-184),
   .addSubImm .W64 .ADD .x0 .x8 48 false,
   .addSubImm .W64 .ADD .x1 .x6 448 false,
   .addSubImm .W64 .ADD .x2 .x3 976 false,
   .bl (-200),
   .addSubImm .W64 .ADD .x6 .x6 456 false,
   .addSubImm .W64 .ADD .x8 .x8 64 false,
   .addSubImm .W64 .SUB .x7 .x7 1 false,
   .b (-108),
   .addSubImm .W64 .ADD .x0 .x4 128 false,
   .addSubImm .W64 .ADD .x1 .x3 1032 false,
   .addSubImm .W64 .ADD .x2 .x3 976 false,
   .bl (-232),
   .b (16),
   .ldr .W64 .X64 false .x9 (.Offset .x3 1352),
   .bitfield .W64 .UBFM .x9 .x9 58 57,
   .addSubShift .W64 .ADD .x8 .x8 .x9 .LSL 0,
   .addSubImm .W64 .ADD .x4 .x4 184 false,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .b (-180),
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

end Libp2p.ScoreDecay.ARM64
