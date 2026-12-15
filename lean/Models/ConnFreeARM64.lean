import Arm64.Trusted.ISA.Semantics
import Reference.ConnFree
import Models.HeapFreeARM64Contract

namespace Libp2p.ConnFree.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xf9400029,0x8b090009,0xf940412a,0xf900413f,0xb900053f,0xf943180b,0xd100056b,0xf903180b,0xf9000bea,0x910043e1,0x97ffe728,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x9 (.Offset .x1 0),
   .addSubShift .W64 .ADD .x9 .x0 .x9 .LSL 0,
   .ldr .W64 .X64 false .x10 (.Offset .x9 128),
   .str .X64 .xzr (.Offset .x9 128),
   .str .W32 .xzr (.Offset .x9 4),
   .ldr .W64 .X64 false .x11 (.Offset .x0 1584),
   .addSubImm .W64 .SUB .x11 .x11 1 false,
   .str .X64 .x11 (.Offset .x0 1584),
   .str .X64 .x10 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 16 false,
   .bl (-25440),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32),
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

end Libp2p.ConnFree.ARM64
