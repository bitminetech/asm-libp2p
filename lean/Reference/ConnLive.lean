import Reference.ShellRoom

namespace Libp2p.ConnLive

export Libp2p.ShellRoom (InBytes)

/-- The pinned phase interval from the Connection layout and conn_live contract. -/
def reference (phase : BitVec 64) : BitVec 64 :=
  if (3 : BitVec 64) ≤ phase ∧ phase ≤ 6 then 1 else 0

theorem within_word (phase : BitVec 64) :
    (if phase - 3 < (4 : BitVec 64) then 1#64 else 0#64) = reference phase := by
  have interval : phase - 3 < (4 : BitVec 64) ↔
      (3 : BitVec 64) ≤ phase ∧ phase ≤ 6 := by bv_omega
  simp only [reference, interval]
  split <;> rfl

theorem reference_fits (phase : BitVec 64) : (reference phase).toNat ≤ 1 := by
  unfold reference
  split <;> decide

theorem boundary_vectors :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0x80000000, 0xffffffff, 0x100000003, 0xffffffffffffffff] :
      List (BitVec 64)).map reference = [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by decide

end Libp2p.ConnLive
