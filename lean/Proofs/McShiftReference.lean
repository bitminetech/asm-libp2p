import Requirements.McShift

namespace Libp2p.McShift

theorem slot_eq {c : Config} {r : Row} {rs : List Row} (v : RowValid c r rs) :
    McTail.adjustedRow (word c.capacity) (word c.head) (word (rs.length+1)) =
    word r.del.target.index := by
  have h := v.head
  have u := v.used
  have hi := v.upper
  unfold McArgs.maxCapacity at hi
  have cap : (word c.capacity).toNat = c.capacity := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have head : (word c.head).toNat = c.head := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have used : (word (rs.length+1)).toNat = rs.length+1 := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [McTail.adjustedRow_eq, cap, head, used, v.index]
  · rw [cap]; exact v.upper
  · rw [head, cap]; exact h
  · rw [used, cap]; exact u

theorem offset_eq (c : Config) (r : Row) :
    word c.entries + word r.del.target.index * word c.stride = offset c r := by
  simp only [offset,word,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem twice (n : Nat) : word n + word n = word (2*n) := by
  simp only [Nat.two_mul,word,BitVec.ofNat_add]

end Libp2p.McShift
