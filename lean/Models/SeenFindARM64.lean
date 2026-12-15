import Arm64.Trusted.ISA.Semantics
import Reference.SeenFind
import Models.IdxFindARM64Contract

namespace Libp2p.SeenFind.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xa9010be1,0x97ffffd9,0xa9410be1,0xf9400049,
   0xf940082a,0xf9400c2b,0xb100053f,0x9b0b2929,0x9a8903e9,0xf9000049,
   0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x1 .x2 (.Offset .sp 16),
   .bl (-156),
   .ldp .W64 false .x1 .x2 (.Offset .sp 16),
   .ldr .W64 .X64 false .x9 (.Offset .x2 0),
   .ldr .W64 .X64 false .x10 (.Offset .x1 16),
   .ldr .W64 .X64 false .x11 (.Offset .x1 24),
   .addSubImm .W64 .ADDS .xzr .x9 1 false,
   .dataProc3 .W64 .MADD .x9 .x9 .x11 .x10,
   .condSelect .W64 .CSEL .x9 .xzr .x9 .EQ,
   .str .X64 .x9 (.Offset .x2 0),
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

end Libp2p.SeenFind.ARM64
