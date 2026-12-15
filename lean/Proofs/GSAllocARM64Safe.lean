import Proofs.GSAllocARM64Memory
namespace Libp2p.GSAlloc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 44000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


variable {k j pos : Nat}


theorem stepSafe (v : Valid q) {a x d} (step : Legal q a x d) :
    Safe s q (record b s q x) := by
  have stateSlot {i : Nat} (ok : Slot q i) :
      ∃ l, Slot q l ∧ ptr s+word i = ptr s+word l := ⟨i,ok,rfl⟩
  have h1464 : ∃ l, Slot q l ∧ ptr s+1464#64 = ptr s+word l := stateSlot (offSlot v)
  have h1472 : ∃ l, Slot q l ∧ ptr s+1472#64 = ptr s+word l := stateSlot (sizeSlot v)
  have h1976 : ∃ l, Slot q l ∧ ptr s+1976#64 = ptr s+word l := stateSlot (usageSlot v)
  cases step with
  | start | large | grow | ready => simp [record,Safe,Inside,h1472,-BitVec.add_right_inj]
  | advance lo le hi _ =>
    have hs := stateSlot (headSlot v (Nat.le_of_lt hi))
    simp [record,Safe,Inside,hs,h1472,-BitVec.add_right_inj]
  | exhausted =>
    have hs := stateSlot (headSlot v (Nat.le_refl q.top))
    simp [record,Safe,Inside,hs,h1472,-BitVec.add_right_inj]
  | @take j k pos lo le hi found =>
    have free := v.free _ (Nat.le_trans lo le) hi _ found
    have hs := stateSlot (headSlot v hi)
    have hn := stateSlot (blockSlots v free.1).2.1
    cases eq : q.next pos with
    | none => simp [record,Safe,Inside,eq,hs,hn,h1464,-BitVec.add_right_inj]
    | some y =>
      have hp := stateSlot (blockSlots v (free.2.2 _ eq).1).2.2.1
      simp [record,Safe,Inside,eq,hs,hn,hp,h1464,-BitVec.add_right_inj]
  | @split j k pos lo le block =>
    have hs := stateSlot (headSlot v (Nat.le_trans (Nat.le_succ _) block.2.1))
    obtain ⟨sa,sb,sc,_⟩ := blockSlots v (upperBlock block (Nat.le_trans lo le))
    rw [←Nat.add_assoc] at sa sb sc
    simp [record,Safe,Inside,hs,stateSlot sa,stateSlot sb,stateSlot sc,-BitVec.add_right_inj]
  | init block =>
    obtain ⟨sa,sb,sc,_⟩ := chunkSlots v block
    simp [record,Safe,Inside,stateSlot sa,stateSlot sb,stateSlot sc,-BitVec.add_right_inj]

  | finish block =>
    have hs := stateSlot (blockSlots v block).1
    simp [record,Safe,Inside,hs,h1976,-BitVec.add_right_inj]

theorem safe {b : Word} (v : Valid q) : Safe s q (events b s q) := by
  suffices ∀ {a xs}, Path q a xs → Safe s q (xs.flatMap (record b s q)) from
    this (plan_path v)
  intro a xs path
  induction path with
  | done => simp [Safe]
  | cons step _ ih =>
    intro o ho
    rcases List.mem_append.mp ho with h|h
    · exact stepSafe (b:=b) (s:=s) v step _ h
    · exact ih _ h

theorem bound {b : Word} {s : State} (v : Valid q) : (events b s q).length ≤ 2600 := by
  have one (x : Action) : (record b s q x).length ≤ 20 := by
    cases x with
    | take k pos => cases e : q.next pos <;> simp [record,e]
    | _ => simp [record]
  have all (xs : List Action) : (xs.flatMap (record b s q)).length ≤ 20*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := one x
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact Nat.le_trans (all _) (Nat.mul_le_mul_left 20 (show (plan q).length ≤ 130 from length_bound v (plan_path v)))

end Libp2p.GSAlloc.ARM64
