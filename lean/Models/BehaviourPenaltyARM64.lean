import Arm64.Trusted.ISA.Semantics

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

abbrev Val := BitVec 64

def words : List (BitVec 32) := [0xf9400021, 0x9e630021, 0xfd400000, 0x1e612800, 0xfd000000, 0xd2800000, 0xd65f03c0]

def image : List (BitVec 8) := words.flatMap (fun w =>
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8])

def x1 : Reg := .gpr 1

def instructions : List Instr :=
  [.ldr .W64 .X64 false x1 (.Offset x1 0),
   .fmovGprVec true 1 0 3 1 1,
   .ldrSimd .D64 0 (.Offset .x0 0),
   .fpDataProc2 1 1 2 0 0,
   .strSimd .D64 0 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem decoded : words.map decode = instructions.map some := by decide +kernel

def program (base : Val) : Program := Program.ofWords base words [] noSyscalls

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 (4 * i)

def HasImage (base : Val) (memory : Memory) : Prop :=
  ∀ i : Fin 7, let loc := site base i
    loc.toNat % 4 = 0 ∧ memory.canExec loc 4 = true ∧ memory.read32 loc = words[i.val]

theorem fetch {base : Val} {memory : Memory} (loaded : HasImage base memory) (i : Fin 7) :
    (program base).fetchMem memory (site base i) = some (instructions[i.val]) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodedHere : decode words[i.val] = some (instructions[i.val]) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decoded
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length by exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word,
    decodedHere, ne_eq, not_true_eq_false]

end Libp2p.BehaviourPenalty.ARM64
