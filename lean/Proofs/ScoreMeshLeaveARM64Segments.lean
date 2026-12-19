import Proofs.OnStreamCloseARM64Ready
import Proofs.ScoreMeshLeaveARM64Steps
import Models.ScoreMeshLeaveARM64Contract

namespace Libp2p.ScoreMeshLeave.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

theorem zOf (a b : Word) : (AddWithCarry64 a (~~~b) true).2.z = (a == b) :=
  OnStreamClose.ARM64.compare_z a b

def roll (b : Word) (s : State) : List (Fin 25) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 25) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 25) → Prop
  | [] => True
  | i::rest => s.pc = address b (4*i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 25) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 25 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,address,r64,evalAddrMode,extendVal,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial

theorem Located.run {b : Word} {s : State} {xs : List (Fin 25)}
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

theorem Segment.append {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b t ys u) : Segment b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | step i pc live fetched grant _ ih => exact .step i pc live fetched grant (ih g)

@[simp] theorem fin0 : (0 : Fin 25).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 25).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 25).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 25).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 25).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 25).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 25).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 25).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 25).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 25).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 25).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 25).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 25).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 25).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 25).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 25).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 25).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 25).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 25).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 25).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 25).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 25).val = 21 := rfl

@[simp] theorem fin22 : (22 : Fin 25).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 25).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 25).val = 24 := rfl

theorem segment_unique {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | step i pc live fetch grant rest ih =>
    cases g with
    | stop => simp at len
    | step j _ _ fetch' _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

end Libp2p.ScoreMeshLeave.ARM64
