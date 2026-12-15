import Proofs.SeenFindARM64Steps
import Models.SeenFindARM64Contract

namespace Libp2p.SeenFind.ARM64
open Arm64
open IdxFind (Word Request)
open IdxFind.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 14) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 14) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 14) → Prop
  | [] => True
  | i::rest => s.pc = address b (4*i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 14) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,IdxFind.ARM64.permitted,instructions,address,r64,evalAddrMode,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals exact h

theorem Located.run {b : Word} {s : State} {xs : List (Fin 14)}
    (h : Located b s xs) : Segment b s (trace b s xs) (roll b s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,allow,tail⟩ := h
    have fetched := fetch_instruction image ⟨i.val,i.isLt⟩
    refine .step i pc live (by rw [pc]; exact fetched) (allowed.grantAt s i allow) ?_
    have step : (program b).evalInst instructions[i.val] s = scalar b s i.val := evalScalar b s i pc allow
    rw [step]
    exact ih tail

def pre : List (Fin 14) := [0,1,2,3]
def post : List (Fin 14) := [4,5,6,7,8,9,10,11,12,13]

end Libp2p.SeenFind.ARM64
