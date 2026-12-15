import Arm64.Trusted.ISA.Semantics
import Reference.ConnSendClose
import Models.HeapFreeARM64Contract

namespace Libp2p.ConnSendClose.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400403,0x37500263,0xf9400025,0xf9400426,0xf9400827,0x8b0700c6,0xcb0600a5,0xf10060bf,0x54000183,0x8b060026,0x910060e7,0xf9400048,0xd2800309,0xd28000aa,0xf9000827,0xf90000c9,0xf90004ca,0xf90008c8,0x9276f863,0x14000002,0xb2770063,0xf9000403,0xd2800000,0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .tbz .W32 true .x3 10 76,
   .ldr .W64 .X64 false .x5 (.Offset .x1 0),
   .ldr .W64 .X64 false .x6 (.Offset .x1 8),
   .ldr .W64 .X64 false .x7 (.Offset .x1 16),
   .addSubShift .W64 .ADD .x6 .x6 .x7 .LSL 0,
   .addSubShift .W64 .SUB .x5 .x5 .x6 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x5 24 false,
   .bCond .CC 48,
   .addSubShift .W64 .ADD .x6 .x1 .x6 .LSL 0,
   .addSubImm .W64 .ADD .x7 .x7 24 false,
   .ldr .W64 .X64 false .x8 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x9 24 0,
   .moveWide .W64 .MOVZ .x10 5 0,
   .str .X64 .x7 (.Offset .x1 16),
   .str .X64 .x9 (.Offset .x6 0),
   .str .X64 .x10 (.Offset .x6 8),
   .str .X64 .x8 (.Offset .x6 16),
   .logicalImm .W64 .AND .x3 .x3 0xfffffffffffffdff,
   .b 8,
   .logicalImm .W64 .ORR .x3 .x3 512,
   .str .X64 .x3 (.Offset .x0 8),
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.ConnSendClose.ARM64
