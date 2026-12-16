import Arm64.Trusted.ISA.Semantics
import Reference.StreamMsProto
import Models.HeapFreeARM64Contract

namespace Libp2p.StreamMsProto.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b47bfd,0x910003fd,0xf9400023,0xa9010fe0,0xf9400421,0x8b010001,0xf9400023,0xa9027fe3,0x91002021,0x910083e0,0x9100c3e2,0x97fff66d,0xa9410fe0,0xf9401be4,0xa90213ff,0xf9001be3,0x910083e1,0x9100e3e2,0x94004246,0xa8cc7bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-192)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .stp .W64 .x0 .x3 (.Offset .sp 16),
   .ldr .W64 .X64 false .x1 (.Offset .x1 8),
   .addSubShift .W64 .ADD .x1 .x0 .x1 .LSL 0,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .stp .W64 .x3 .xzr (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .x1 8 false,
   .addSubImm .W64 .ADD .x0 .sp 32 false,
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-9804),
   .ldp .W64 false .x0 .x3 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .sp 48),
   .stp .W64 .xzr .x4 (.Offset .sp 32),
   .str .X64 .x3 (.Offset .sp 48),
   .addSubImm .W64 .ADD .x1 .sp 32 false,
   .addSubImm .W64 .ADD .x2 .sp 56 false,
   .bl 67864,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 192),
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

end Libp2p.StreamMsProto.ARM64
