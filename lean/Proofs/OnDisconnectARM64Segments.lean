import Proofs.OnDisconnectARM64SegmentsPart0
import Proofs.OnDisconnectARM64Steps
import Models.OnDisconnectARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 100000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 46) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 46) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 46) → Prop
  | [] => True
  | i::rest => s.pc = address b (4 * i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 46) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  have bound : i.val < 46 := i.isLt
  exact allowed.grantAt0 s i h (by omega)

theorem Located.run {b : Word} {s : State} {xs : List (Fin 46)}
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

@[simp] theorem fin0 : (0 : Fin 46).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 46).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 46).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 46).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 46).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 46).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 46).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 46).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 46).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 46).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 46).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 46).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 46).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 46).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 46).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 46).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 46).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 46).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 46).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 46).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 46).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 46).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 46).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 46).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 46).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 46).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 46).val = 26 := rfl
@[simp] theorem fin28 : (28 : Fin 46).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 46).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 46).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 46).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 46).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 46).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 46).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 46).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 46).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 46).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 46).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 46).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 46).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 46).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 46).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 46).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 46).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 46).val = 45 := rfl
@[simp] theorem fin27 : (27 : Fin 46).val = 27 := rfl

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



end Libp2p.OnDisconnect.ARM64
