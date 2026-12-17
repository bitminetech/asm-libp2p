import Arm64.Trusted.ISA.Semantics
import Reference.ShellWsaStart
import Proofs.Baseline

namespace Libp2p.ShellWsaStart.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xa9be7bfd,0x910003fd,0xa90153f3,0xd10683ff,0xaa0003f3,0x52804040,
   0x910003e1,0x9400d738,0xd2800109,0x35000080,0xd280002a,0xf900266a,
   0xd2800009,0xaa0903e0,0x910683ff,0xa94153f3,0xa8c27bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .addSubImm .W64 .SUB .sp .sp 416 false,
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .moveWide .W32 .MOVZ .x0 514 0,
   .addSubImm .W64 .ADD .x1 .sp 0 false,
   .bl 220384,
   .moveWide .W64 .MOVZ (.gpr 9) 8 0,
   .cbz .W32 true .x0 16,
   .moveWide .W64 .MOVZ (.gpr 10) 1 0,
   .str .X64 (.gpr 10) (.Offset (.gpr 19) 72),
   .moveWide .W64 .MOVZ (.gpr 9) 0 0,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 9) .LSL 0,
   .addSubImm .W64 .ADD .sp .sp 416 false,
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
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

end Libp2p.ShellWsaStart.ARM64
