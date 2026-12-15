import Arm64.Trusted.ISA.Semantics
import Reference.PeerEvict
import Models.PeerReleaseARM64Contract

namespace Libp2p.PeerEvict.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bf7bfd,0x910003fd,0xf9400404,0xd2800005,0x92800006,0xd2801707,
   0xb4000184,0xd1000484,0x9b070888,0xb9400509,0x7100093f,0x54ffff61,
   0xf9404d09,0xeb06013f,0x54ffff08,0xaa0903e6,0x91000485,0x17fffff5,
   0xf9000065,0xb40000e5,0xd10004a5,0x9b0708a2,0xf9400004,0x9b057c84,
   0x8b040c21,0x9400001b,0xd2800000,0xa8c17bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x4 (.Offset .x0 8),
   .moveWide .W64 .MOVZ .x5 0 0,
   .moveWide .W64 .MOVN .x6 0 0,
   .moveWide .W64 .MOVZ .x7 184 0,
   .cbz .W64 false .x4 48,
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .dataProc3 .W64 .MADD .x8 .x4 .x7 .x2,
   .ldr .W32 .W32 false .x9 (.Offset .x8 4),
   .addSubImm .W32 .SUBS .xzr .x9 2 false,
   .bCond .NE (-20),
   .ldr .W64 .X64 false .x9 (.Offset .x8 152),
   .addSubShift .W64 .SUBS .xzr .x9 .x6 .LSL 0,
   .bCond .HI (-32),
   .logicalShift .W64 .ORR .x6 .xzr .x9 .LSL 0,
   .addSubImm .W64 .ADD .x5 .x4 1 false,
   .b (-44),
   .str .X64 .x5 (.Offset .x3 0),
   .cbz .W64 false .x5 28,
   .addSubImm .W64 .SUB .x5 .x5 1 false,
   .dataProc3 .W64 .MADD .x2 .x5 .x7 .x2,
   .ldr .W64 .X64 false .x4 (.Offset .x0 0),
   .dataProc3 .W64 .MADD .x4 .x4 .x5 .xzr,
   .addSubShift .W64 .ADD .x1 .x1 .x4 .LSL 3,
   .bl 108,
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.PeerEvict.ARM64
