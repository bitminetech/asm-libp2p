import Arm64.Trusted.ISA.Semantics
import Reference.StreamRemoteFin
import Models.HeapFreeARM64Contract

namespace Libp2p.QFinNotify.ARM64
open Libp2p.StreamRemoteFin

open Arm64

def words : List (BitVec 32) :=
  [0xf9400c03,0x373003a3,0xb27a0063,0x36200043,0xb2780063,0xf9401004,0xf1000c9f,0x540000a0,0xf100049f,0x54000288,0xb27d0063,0x14000012,0x36380223,0xf9400025,0xf9400426,0xf9400827,0x8b0700c6,0xcb0600a5,0xf10060bf,0x540001a3,0x8b060026,0x910060e7,0xaa0203e8,0xd2800309,0xd28001ca,0xf9000827,0xf90000c9,0xf90004ca,0xf90008c8,0xf9000c03,0xd2800000,0xd65f03c0,0xd2800020,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 24),
   .tbz .W32 true .x3 6 116,
   .logicalImm .W64 .ORR .x3 .x3 64,
   .tbz .W32 false .x3 4 8,
   .logicalImm .W64 .ORR .x3 .x3 256,
   .ldr .W64 .X64 false .x4 (.Offset .x0 32),
   .addSubImm .W64 .SUBS .xzr .x4 3 false,
   .bCond .EQ 20,
   .addSubImm .W64 .SUBS .xzr .x4 1 false,
   .bCond .HI 80,
   .logicalImm .W64 .ORR .x3 .x3 8,
   .b 72,
   .tbz .W32 false .x3 7 68,
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .ldr .W64 .X64 false .x6 (.Offset .x1 8),
   .ldr .W64 .X64 false .x7 (.Offset .x1 16),
   .addSubShift .W64 .ADD .x6 .x6 .x7 .LSL 0,
   .addSubShift .W64 .SUB .x5 .x5 .x6 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x5 24 false,
   .bCond .CC 52,
   .addSubShift .W64 .ADD .x6 .x1 .x6 .LSL 0,
   .addSubImm .W64 .ADD .x7 .x7 24 false,
   .logicalShift .W64 .ORR .x8 .xzr .x2 .LSL 0,
   .moveWide .W64 .MOVZ .x9 24 0,
   .moveWide .W64 .MOVZ .x10 14 0,
   .str .X64 .x7 (.Offset .x1 16),
   .str .X64 .x9 (.Offset .x6 0),
   .str .X64 .x10 (.Offset .x6 8),
   .str .X64 .x8 (.Offset .x6 16),
   .str .X64 .x3 (.Offset .x0 24),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 1 0,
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

end Libp2p.QFinNotify.ARM64
