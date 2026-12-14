namespace Libp2p.GsProposal

abbrev Word := BitVec 64

def configExtent : Nat := 696
def v12Offset : Nat := 640
def v13Offset : Nat := 688
def messageBytes : Nat := 15
def outputBytes : Nat := 16

/-- Values accepted by the node configuration validator. -/
def Valid (v12 v13 : Word) : Prop := v13.toNat ≤ v12.toNat ∧ v12.toNat ≤ 1

inductive Version where
  | v11 | v12 | v13
  deriving DecidableEq

/-- The locally enabled newest protocol takes priority, with v1.1 as fallback. -/
def select (v12 v13 index : Word) : Version :=
  if v13 = 1 ∧ index = 0 then .v13
  else if v12 = 1 ∧ index = v13 then .v12
  else .v11

def row : Version → Nat
  | .v11 => 0
  | .v12 => 1
  | .v13 => 2

def bytes (v : Version) : List UInt8 :=
  (match v with
    | .v11 => "/meshsub/1.1.0\n"
    | .v12 => "/meshsub/1.2.0\n"
    | .v13 => "/meshsub/1.3.0\n").toUTF8.data.toList ++ [0]

def pack (b : List UInt8) : Word :=
  b.foldr (fun byte rest => byte.toBitVec.zeroExtend 64 ||| rest <<< (8 : Nat)) 0

def proposal (v : Version) : Word × Word :=
  (pack ((bytes v).take 8), pack ((bytes v).drop 8))

def table : List UInt8 := bytes .v11 ++ bytes .v12 ++ bytes .v13

theorem output_size (v : Version) : (bytes v).length = outputBytes := by cases v <;> decide +kernel

theorem row_bound (v : Version) : row v < 3 := by cases v <;> decide +kernel

theorem saturation {v12 v13 index : Word} (valid : Valid v12 v13) :
    (if index ≤ v12 + v13 then (v12 + v13) - index else 0#64) =
      BitVec.ofNat 64 (row (select v12 v13 index)) := by
  have h12 : v12.toNat = 0 ∨ v12.toNat = 1 := by unfold Valid at valid; omega
  have h13 : v13.toNat = 0 ∨ v13.toNat = 1 := by unfold Valid at valid; omega
  rcases h12 with h | h <;> rcases h13 with g | g
  · have e : v12 = 0#64 := BitVec.eq_of_toNat_eq h
    have f : v13 = 0#64 := BitVec.eq_of_toNat_eq g
    subst v12 v13
    have z : index ≤ 0#64 ↔ index = 0#64 := by
      change index.toNat ≤ 0 ↔ _
      exact ⟨fun h => BitVec.eq_of_toNat_eq (by omega), fun h => h ▸ Nat.le_refl _⟩
    rw [show 0#64 + 0#64 = 0#64 by decide]
    by_cases k : index = 0#64 <;> simp [z, select, row, k]
  · unfold Valid at valid
    omega
  · have e : v12 = 1#64 := BitVec.eq_of_toNat_eq h
    have f : v13 = 0#64 := BitVec.eq_of_toNat_eq g
    subst v12 v13
    by_cases k : index = 0#64
    · simp [k, select, row]
    · by_cases j : index = 1#64
      · simp [j, select, row]
      · have above : ¬ index ≤ 1#64 := by
          intro a
          change index.toNat ≤ 1 at a
          have eq : index.toNat = 0 ∨ index.toNat = 1 := by omega
          exact eq.elim (fun a => k (BitVec.eq_of_toNat_eq a)) (fun a => j (BitVec.eq_of_toNat_eq a))
        simp [select, row, k, above]
  · have e : v12 = 1#64 := BitVec.eq_of_toNat_eq h
    have f : v13 = 1#64 := BitVec.eq_of_toNat_eq g
    subst v12 v13
    by_cases k : index = 0#64
    · simp [k, select, row]
    · by_cases j : index = 1#64
      · simp [j, select, row]
      · by_cases m : index = 2#64
        · simp [m, select, row]
        · have above : ¬ index ≤ 2#64 := by
            intro a
            change index.toNat ≤ 2 at a
            have eq : index.toNat = 0 ∨ index.toNat = 1 ∨ index.toNat = 2 := by omega
            rcases eq with a | a | a
            · exact k (BitVec.eq_of_toNat_eq a)
            · exact j (BitVec.eq_of_toNat_eq a)
            · exact m (BitVec.eq_of_toNat_eq a)
          rw [show 1#64 + 1#64 = 2#64 by decide]
          simp [select, row, k, j, above]

end Libp2p.GsProposal
