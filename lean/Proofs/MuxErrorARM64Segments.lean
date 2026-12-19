import Proofs.MuxErrorARM64SegmentsPart0
import Proofs.MuxErrorARM64Steps
import Models.MuxErrorARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 100000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 11) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 11) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 11) → Prop
  | [] => True
  | i::rest => s.pc = address b (4 * i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 11) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  have bound : i.val < 11 := i.isLt
  exact allowed.grantAt0 s i h (by omega)

theorem Located.run {b : Word} {s : State} {xs : List (Fin 11)}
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

@[simp] theorem fin0 : (0 : Fin 11).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 11).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 11).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 11).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 11).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 11).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 11).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 11).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 11).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 11).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 11).val = 10 := rfl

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



end Libp2p.MuxError.ARM64
