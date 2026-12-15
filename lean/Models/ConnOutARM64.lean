import Arm64.Trusted.ISA.Semantics
import Reference.ConnOut
import Models.MsPutARM64Contract

namespace Libp2p.ConnOut.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9b57bfd,0x910003fd,0xf9000be0,0xaa0203e0,0x910083e2,0x97fffe73,
   0xf9400be0,0x910083e1,0x910063e2,0x97fff1a7,0xb50001c0,0xf9400be4,
   0xf9400fe5,0x91028084,0x8b050085,0x9100a3e1,0xf94013e3,0xd2800002,
   0xeb03005f,0x540000a0,0x38626826,0x382268a6,0x91000442,0x17fffffb,
   0xa8cb7bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-176)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .str .X64 .x0 (.Offset .sp 16),
   .logicalShift .W64 .ORR .x0 .xzr .x2 .LSL 0,
   .addSubImm .W64 .ADD .x2 .sp 32 false,
   .bl (-1588),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x1 .sp 32 false,
   .addSubImm .W64 .ADD .x2 .sp 24 false,
   .bl (-14692),
   .cbz .W64 true .x0 56,
   .ldr .W64 .X64 false .x4 (.Offset .sp 16),
   .ldr .W64 .X64 false .x5 (.Offset .sp 24),
   .addSubImm .W64 .ADD .x4 .x4 160 false,
   .addSubShift .W64 .ADD .x5 .x4 .x5 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 40 false,
   .ldr .W64 .X64 false .x3 (.Offset .sp 32),
   .moveWide .W64 .MOVZ .x2 0 0,
   .addSubShift .W64 .SUBS .xzr .x2 .x3 .LSL 0,
   .bCond .EQ 20,
   .ldr .W32 .B8 false .x6 (.RegOffset .x1 .x2 .UXTX 0),
   .str .B8 .x6 (.RegOffset .x5 .x2 .UXTX 0),
   .addSubImm .W64 .ADD .x2 .x2 1 false,
   .b (-20),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 176),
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

end Libp2p.ConnOut.ARM64
