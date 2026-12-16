import Arm64.Trusted.ISA.Semantics
import Reference.StreamPropose
import Models.HeapFreeARM64Contract

namespace Libp2p.StreamPropose.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bc7bfd,0x910003fd,0xf9400023,0xa9010fe0,0x8b030004,0xf9409085,0xb5000185,0x9104c081,0x91082000,0x9100a3e2,0x940000de,0xf9400be0,0xd28001e3,0xf90013e3,0x910063e1,0x9100a3e2,0x94000060,0x14000007,0xf9409886,0xd2801107,0x9b0714c5,0xf90013e5,0x910063e1,0x9400006d,0xa8c47bfd,0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .stp .W64 .x0 .x3 (.Offset .sp 16),
   .addSubShift .W64 .ADD .x4 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x5 (.Offset .x4 288),
   .cbz .W64 true .x5 (48),
   .addSubImm .W64 .ADD .x1 .x4 304 false,
   .addSubImm .W64 .ADD .x0 .x0 520 false,
   .addSubImm .W64 .ADD .x2 .sp 40 false,
   .bl 888,
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .moveWide .W64 .MOVZ .x3 15 0,
   .str .X64 .x3 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .sp 24 false,
   .addSubImm .W64 .ADD .x2 .sp 40 false,
   .bl 384,
   .b (28),
   .ldr .W64 .X64 false .x6 (.Offset .x4 304),
   .moveWide .W64 .MOVZ .x7 136 0,
   .dataProc3 .W64 .MADD .x5 .x6 .x7 .x5,
   .str .X64 .x5 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .sp 24 false,
   .bl 436,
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

end Libp2p.StreamPropose.ARM64
