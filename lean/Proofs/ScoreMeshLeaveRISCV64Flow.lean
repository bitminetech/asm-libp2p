import Proofs.ScoreMeshLeaveRISCV64Finite
import Proofs.ScoreMeshLeaveRISCV64Fetch
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


open LeanRV64D LeanRV64D.Functions

inductive Walk : Nat → Nat → ScalarState → List Nat → ScalarState → Prop
  | done {i : Nat} {s : ScalarState} : Walk i i s [] s
  | step {i j k : Nat} {s t u : ScalarState} {path : List Nat}
      (index : i < 159) (inBlock : 40 ≤ i ∧ i < 137)
      (retire : scalarStep (ScoreMeshLeave.RISCV64.siteAt ⟨i,index⟩) s = some (.offset (j*4), t))
      (rest : Walk j k t path u) : Walk i k s (i :: path) u

theorem Walk.append {i j k : Nat} {s t u : ScalarState} {xs ys : List Nat}
    (p : Walk i j s xs t) (q : Walk j k t ys u) : Walk i k s (xs ++ ys) u := by
  induction p with
  | done => exact q
  | step idx h r _ ih => exact .step idx h r (ih q)

abbrev Facts := ScalarState → Prop

/-- A single instruction trace works for all choices of unrelated registers. -/
def Flow (i j budget : Nat) (P Q : Facts) : Prop :=
  ∃ path : List Nat, path.length ≤ budget ∧
    ∀ s, P s → ∃ t, Walk i j s path t ∧ Q t

theorem Flow.seq {i j k n m : Nat} {P Q R : Facts}
    (a : Flow i j n P Q) (b : Flow j k m Q R) : Flow i k (n+m) P R := by
  obtain ⟨xs,hx,a⟩ := a
  obtain ⟨ys,hy,b⟩ := b
  refine ⟨xs++ys, by rw [List.length_append]; omega,fun s hs => ?_⟩
  obtain ⟨t,xt,ht⟩ := a s hs
  obtain ⟨u,yu,hu⟩ := b t ht
  exact ⟨u,xt.append yu,hu⟩

theorem Flow.weaken {i j n m : Nat} {P Q : Facts}
    (a : Flow i j n P Q) (le : n ≤ m) : Flow i j m P Q := by
  obtain ⟨xs,hx,a⟩ := a
  exact ⟨xs,Nat.le_trans hx le,a⟩

theorem Flow.post {i j n : Nat} {P Q R : Facts}
    (a : Flow i j n P Q) (h : ∀ s, Q s → R s) : Flow i j n P R := by
  obtain ⟨xs,hx,a⟩ := a
  refine ⟨xs,hx,fun s hs => ?_⟩
  obtain ⟨t,xt,ht⟩ := a s hs
  exact ⟨t,xt,h t ht⟩

def flagWord (flags : Exceptions) : Word :=
  if flags.invalid then 16 else if flags.overflow then 5 else if flags.inexact then 1 else 0

def bit (v : Bool) : Word := if v then 1 else 0

def at40 (r13 r14 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 13) = r13 ∧
  s.read (.Regidx 14) = r14

def at47 (r13 r14 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 13) = r13 ∧
  s.read (.Regidx 14) = r14 ∧
  s.read (.Regidx 12) = r12

def at59 (r13 r15 r16 r6 r17 r28 r7 r5 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 13) = r13 ∧
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 16) = r16 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 17) = r17 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 7) = r7 ∧
  s.read (.Regidx 5) = r5 ∧
  s.read (.Regidx 12) = r12

def at62 (r15 r16 r6 r17 r28 r7 r5 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 16) = r16 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 17) = r17 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 7) = r7 ∧
  s.read (.Regidx 5) = r5 ∧
  s.read (.Regidx 12) = r12

def at66 (r15 r16 r6 r17 r28 r7 r5 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 16) = r16 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 17) = r17 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 7) = r7 ∧
  s.read (.Regidx 5) = r5 ∧
  s.read (.Regidx 12) = r12

def at70 (r15 r16 r6 r17 r28 r7 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 16) = r16 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 17) = r17 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 7) = r7 ∧
  s.read (.Regidx 12) = r12

def at83 (r15 r6 r17 r28 r7 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 17) = r17 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 7) = r7 ∧
  s.read (.Regidx 12) = r12

def at85 (r15 r6 r28 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 28) = r28

def at93 (r15 r6 r28 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 12) = r12

def at95 (r15 r6 r28 r29 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 29) = r29

def at103 (r15 r6 r28 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 15) = r15 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 28) = r28

def at115 (r13 r12 r28 r5 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 13) = r13 ∧
  s.read (.Regidx 12) = r12 ∧
  s.read (.Regidx 28) = r28 ∧
  s.read (.Regidx 5) = r5

def at118 (r13 r12 r28 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 13) = r13 ∧
  s.read (.Regidx 12) = r12 ∧
  s.read (.Regidx 28) = r28

def at121 (r13 r16 r6 r17 r7 r5 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 13) = r13 ∧
  s.read (.Regidx 16) = r16 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 17) = r17 ∧
  s.read (.Regidx 7) = r7 ∧
  s.read (.Regidx 5) = r5 ∧
  s.read (.Regidx 12) = r12

def at126 (r16 r6 r17 r5 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 16) = r16 ∧
  s.read (.Regidx 6) = r6 ∧
  s.read (.Regidx 17) = r17 ∧
  s.read (.Regidx 5) = r5 ∧
  s.read (.Regidx 12) = r12

def at133 (r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 12) = r12

def at137 (r13 r12 : Word) (s : ScalarState) : Prop :=
  s.read (.Regidx 13) = r13 ∧
  s.read (.Regidx 12) = r12


def answer (v : Word × Exceptions) := at137 v.1 (flagWord v.2)

end Libp2p.ScoreMeshLeave.RISCV64.Sum
