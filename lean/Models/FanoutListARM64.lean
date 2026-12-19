import Arm64.Trusted.ISA.Semantics
import Reference.FanoutList
import Models.HeapFreeARM64Contract

namespace Libp2p.FanoutList.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9ba7bfd,0x910003fd,0xa90107e0,0xa9020fe2,0xa90317e4,0xf9400046,0xf9400847,0xa9041fe6,0xf9401446,0xf9009886,0xf9409486,0xb50003a6,0xf900085f,0x97fffcd7,0xa94203e1,0xf9400023,0xa9050fff,0x910143e1,0xf9401fe2,0x97ffc5bd,0xa94107e0,0xa9420fe2,0xf9401be4,0xf94027e5,0xf9402fe6,0xeb0500df,0x54000042,0xaa0603e5,0xf9009485,0xf9400446,0xd2800007,0xeb0500ff,0x54000102,0xb8677868,0x9b060508,0xf9400109,0xb27e0129,0xf9000109,0x910004e7,0x17fffff8,0xf94023e4,0xf9000044,0xd2800084,0xf9000844,0xd2fffe04,0xf9001044,0x97fffcb6,0xa8c67bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .stp .W64 .x2 .x3 (.Offset .sp 32),
   .stp .W64 .x4 .x5 (.Offset .sp 48),
   .ldr .W64 .X64 false .x6 (.Offset .x2 0),
   .ldr .W64 .X64 false .x7 (.Offset .x2 16),
   .stp .W64 .x6 .x7 (.Offset .sp 64),
   .ldr .W64 .X64 false .x6 (.Offset .x2 40),
   .str .W64 .x6 (.Offset .x4 304),
   .ldr .W64 .X64 false .x6 (.Offset .x4 296),
   .cbz .W64 true .x6 116,
   .str .W64 .xzr (.Offset .x2 16),
   .bl (-3236),
   .ldp .W64 false .x1 .x0 (.Offset .sp 32),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .stp .W64 .xzr .x3 (.Offset .sp 80),
   .addSubImm .W64 .ADD .x1 .sp 80 false,
   .ldr .W64 .X64 false .x2 (.Offset .sp 56),
   .bl (-59660),
   .ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldp .W64 false .x2 .x3 (.Offset .sp 32),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .ldr .W64 .X64 false .x5 (.Offset .sp 72),
   .ldr .W64 .X64 false .x6 (.Offset .sp 88),
   .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0,
   .bCond .CS (8),
   .logicalShift .W64 .ORR .x5 .xzr .x6 .LSL 0,
   .str .W64 .x5 (.Offset .x4 296),
   .ldr .W64 .X64 false .x6 (.Offset .x2 8),
   .moveWide .W64 .MOVZ .x7 0 0,
   .addSubShift .W64 .SUBS .xzr .x7 .x5 .LSL 0,
   .bCond .CS (32),
   .ldr .W32 .W32 false .x8 (.RegOffset .x3 .x7 .UXTX 2),
   .dataProc3 .W64 .MADD .x8 .x8 .x6 .x1,
   .ldr .W64 .X64 false .x9 (.Offset .x8 0),
   .logicalImm .W64 .ORR .x9 .x9 4,
   .str .W64 .x9 (.Offset .x8 0),
   .addSubImm .W64 .ADD .x7 .x7 1 false,
   .b (-32),
   .ldr .W64 .X64 false .x4 (.Offset .sp 64),
   .str .W64 .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x4 4 0,
   .str .W64 .x4 (.Offset .x2 16),
   .moveWide .W64 .MOVZ .x4 65520 48,
   .str .W64 .x4 (.Offset .x2 32),
   .bl (-3368),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 96),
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

end Libp2p.FanoutList.ARM64
