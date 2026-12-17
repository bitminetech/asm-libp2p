import Arm64.Trusted.ISA.Semantics
import Reference.ShellNoConnreset
import Proofs.Baseline

namespace Libp2p.ShellNoConnreset.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd,0x910003fd,0xd10043ff,0xa9007fff,0xf9400000,0xd2800181,0xf2b30001,
   0x910023e2,0xd2800083,0xd2800004,0xd2800005,0x910033e6,0xd2800007,0x9400d690,
   0x7100001f,0xd2800109,0x9a8903e0,0x910043ff,0xa8c17bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .addSubImm .W64 .SUB .sp .sp 16 false,
   .stp .W64 .xzr .xzr (.Offset .sp 0),
   .ldr .W64 .X64 false .x0 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x1 12 0,
   .moveWide .W64 .MOVK .x1 0x9800 16,
   .addSubImm .W64 .ADD (.gpr 2) .sp 8 false,
   .moveWide .W64 .MOVZ (.gpr 3) 4 0,
   .moveWide .W64 .MOVZ (.gpr 4) 0 0,
   .moveWide .W64 .MOVZ (.gpr 5) 0 0,
   .addSubImm .W64 .ADD (.gpr 6) .sp 12 false,
   .moveWide .W64 .MOVZ (.gpr 7) 0 0,
   .bl 219712,
   .addSubImm .W32 .SUBS .xzr .x0 0 false,
   .moveWide .W64 .MOVZ (.gpr 9) 8 0,
   .condSelect .W64 .CSEL .x0 .xzr (.gpr 9) .EQ,
   .addSubImm .W64 .ADD .sp .sp 16 false,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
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

end Libp2p.ShellNoConnreset.ARM64
