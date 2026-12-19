import Arm64.Trusted.ISA.Semantics
import Reference.QDialFailed
import Models.HeapFreeARM64Contract

namespace Libp2p.QDialFailed.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bc7bfd,0x910003fd,0xf9000be0,0xf9000fe2,0xf90013e3,0xf9001fe1,0x9100c3e2,0x97ffb3ed,0xf9401be4,0xf100009f,0x540002e0,0xf9400be0,0x8b000084,0xf9400486,0x927600c6,0xf10000df,0x54000220,0xf9400085,0xd360fca5,0xf10004bf,0x540001a1,0xf9401fe0,0x91002000,0x9100a3e1,0x97fffea4,0xf9400be0,0x9100a3e1,0xf9400fe2,0xf94013e3,0x94001b27,0xf9400be0,0x9100c3e1,0x97ffcb60,0xd2800000,0xa8c47bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .W64 .x0 (.Offset .sp 16),
   .str .W64 .x2 (.Offset .sp 24),
   .str .W64 .x3 (.Offset .sp 32),
   .str .W64 .x1 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-77900),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .addSubImm .W64 .SUBS .xzr .x4 0 false,
   .bCond .EQ (92),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0,
   .ldr .W64 .X64 false .x6 (.Offset .x4 8),
   .logicalImm .W64 .AND .x6 .x6 1024,
   .addSubImm .W64 .SUBS .xzr .x6 0 false,
   .bCond .EQ (68),
   .ldr .W64 .X64 false .x5 (.Offset .x4 0),
   .bitfield .W64 .UBFM .x5 .x5 32 63,
   .addSubImm .W64 .SUBS .xzr .x5 1 false,
   .bCond .NE (52),
   .ldr .W64 .X64 false .x0 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x0 .x0 8 false,
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .bl (-1392),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .ldr .W64 .X64 false .x2 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .sp 32),
   .bl (27804),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 48 false,
   .bl (-53888),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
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

end Libp2p.QDialFailed.ARM64
