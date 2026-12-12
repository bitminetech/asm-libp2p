import Init.Data.BitVec

namespace Libp2p.SeenDelivered

def capacity : Nat := 12

/-- The cache records peer slots as unsigned 16-bit values. The caller's
full-width query participates in equality without truncation. -/
def membership (peer : BitVec 64) (entries : List (BitVec 16)) : BitVec 64 :=
  if peer ∈ entries.map (BitVec.zeroExtend 64) then 1 else 0

def reference (peer : BitVec 64) (entry : Option (List (BitVec 16))) : BitVec 64 :=
  membership peer (entry.getD [])

structure Geometry (query table output count : Nat) : Prop where
  queryAligned : query % 8 = 0
  tableAligned : table % 8 = 0
  outputAligned : output % 8 = 0
  queryFits : query + 16 ≤ 2^64
  tableFits : table + 2 * capacity ≤ 2^64
  outputFits : output + 8 ≤ 2^64
  countFits : count ≤ capacity
  queryDisjoint : output + 8 ≤ query ∨ query + 16 ≤ output
  tableDisjoint : output + 8 ≤ table ∨ table + 2 * capacity ≤ output

theorem slot_bounds {query table output count index : Nat}
    (geometry : Geometry query table output count) (active : index < count) :
    (table + 2 * index) % 2 = 0 ∧
    table + 2 * index + 2 ≤ table + 2 * capacity ∧
    table + 2 * index + 2 ≤ 2^64 := by
  have ht := geometry.tableFits
  have hc := geometry.countFits
  have ha := geometry.tableAligned
  omega

theorem boundary_vectors :
    reference 0 none = 0 ∧
    reference 0 (some []) = 0 ∧
    reference 0 (some [0, 7]) = 1 ∧
    reference 65535 (some [0, 7, 65535]) = 1 ∧
    reference 65536 (some [0, 7, 65535]) = 0 ∧
    reference 65535 (some (List.replicate 11 0 ++ [65535])) = 1 ∧
    reference 7 (some (List.replicate 12 0)) = 0 := by
  decide

end Libp2p.SeenDelivered
