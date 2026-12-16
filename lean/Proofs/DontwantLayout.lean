import Reference.Dontwant

namespace Libp2p.Dontwant

theorem same_addresses {q r : Request} (layout : SameLayout q r) (state : Word) :
    record state q = record state r := by
  obtain ⟨start,entries,peer,_⟩ := layout
  funext i
  simp only [record,ring,start,entries,peer]

theorem same_scan {α : Type} {q r : Request} (layout : SameLayout q r)
    (data : Word) (empty : List α) (test age : Nat → List α)
    (init probe : List α) (pair : Word → Word → List α)
    (next advance hit : List α) (atRow : Nat → Word) (i : Nat) (rows : List Entry) :
    scan q data empty test age init probe pair next advance hit atRow i rows =
    scan r data empty test age init probe pair next advance hit atRow i rows := by
  obtain ⟨_,_,_,now,ttl,count,needle⟩ := layout
  induction rows generalizing i with
  | nil => rfl
  | cons e es ih =>
    have ageEq : live q e ↔ live r e := by simp only [live,now,ttl]
    have equal : matchesID q e ↔ matchesID r e := by simp only [matchesID,ageEq,needle]
    simp only [scan,count,ageEq,equal,needle,ih]

end Libp2p.Dontwant
