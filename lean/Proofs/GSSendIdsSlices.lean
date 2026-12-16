import Proofs.GSSendIdsSpan
namespace Libp2p.GSSendIds
open GSRpc (code)
def Room (a d : Word) (n : Nat) :=
  ∃ j : Nat, j % 8 = 0 ∧ j + 24*n + 56 ≤ 196712 ∧ d = a+word j

def FieldSlot (a x : Word) :=
  ∃ i : Nat, 48 ≤ i ∧ i+8 ≤ 196712 ∧ i % 8 = 0 ∧ x = a+word i

variable {a d : Word} {n : Nat} {q : Request}

theorem startRoom (v : Valid q) (a : Word) : Room a a q.parts.length :=
  ⟨0,rfl,by have := partCount v;omega,by simp [word,GSRpc.word,GSAlloc.word]⟩

theorem Room.key (h : Room a d n) : FieldSlot a (d+48) := by
  obtain ⟨j,hj,lim,rfl⟩ := h
  exact ⟨j+48,by omega,by omega,by omega,by simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]⟩
theorem Room.len (h : Room a d (n+1)) : FieldSlot a (d+56) := by
  obtain ⟨j,hj,lim,rfl⟩ := h
  exact ⟨j+56,by omega,by omega,by omega,by simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]⟩
theorem Room.off (h : Room a d (n+1)) : FieldSlot a (d+64) := by
  obtain ⟨j,hj,lim,rfl⟩ := h
  exact ⟨j+64,by omega,by omega,by omega,by simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]⟩
theorem Room.next (h : Room a d (n+1)) : Room a (d+24) n := by
  obtain ⟨j,hj,lim,rfl⟩ := h
  exact ⟨j+24,by omega,by omega,by simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem pack_cons (f : Part) (fs : List Part) : pack (f::fs) = f.encode ++ pack fs := rfl

theorem firstSize (k : Field) (xs : List Part) :
    (control k xs).size+1+word (code (control k xs).size).length =
    word (pack (control k xs :: xs)).length := by
  rw [pack_cons,encodeEq,wirePart]
  simp [Part.size,control,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm]

theorem slotApart {p a : Word} {i j : Nat} (hi : i+8 ≤ 196712) (hj : j+8 ≤ 196712)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) (h : SeenFind.AtByte (p+word i) 8 a) :
    ¬SeenFind.AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,GSRpc.word,GSAlloc.word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

end Libp2p.GSSendIds
