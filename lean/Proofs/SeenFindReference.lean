import Reference.SeenFind
import Proofs.IdxFindReference

namespace Libp2p.SeenFind
open IdxFind

theorem header {cache : Cache} {q : Request} (v : Valid cache q) : 2008 ≤ q.table := by
  have h := v.geometry
  cases cache with
  | seen => exact h.1.entriesAfterHeader
  | message => exact h.entriesAfterHeader

theorem bounds {cache : Cache} {q : Request} {e : Entry} (v : Valid cache q)
    (member : e ∈ q.entries) :
    0 < offset q e ∧ offset q e % 8 = 0 ∧ offset q e + q.stride ≤ q.extent := by
  have m := Nat.mul_le_mul_right q.stride (v.index.rows e member).2
  rw [Nat.succ_mul] at m
  have table := v.index.table
  have lower := header v
  unfold offset
  refine ⟨by omega,?_,by omega⟩
  rw [Nat.add_mod,Nat.mul_mod,v.index.alignedStride,v.index.aligned]
  simp

theorem outcome {cache : Cache} {q : Request} (v : Valid cache q) : Outcome q := by
  cases found : first q with
  | none => exact .inl ⟨found,by simp [reference,found]⟩
  | some e =>
    have mem : e ∈ q.entries := List.mem_of_find?_eq_some found
    have matchName : e.name = name q := by
      have p := List.find?_some found
      simpa using p
    obtain ⟨pos,align,fit⟩ := bounds v mem
    have lt : offset q e < 2^64 := by have := v.index.extent; omega
    have value : (reference q).toNat = offset q e := by
      simp [reference,found,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    right
    refine ⟨e,found,matchName,mem,?_,value,value ▸ align,value ▸ fit⟩
    intro zero
    rw [zero] at value
    simp at value
    omega

theorem convert {cache : Cache} {q : Request} (v : Valid cache q) :
    let number := IdxFind.reference q
    (if number = sentinel then 0#64 else
      BitVec.ofNat 64 q.table + number * BitVec.ofNat 64 q.stride) = reference q := by
  have h : IdxFind.reference q = ((first q).map (fun e => BitVec.ofNat 64 e.index)).getD sentinel :=
    IdxFind.outcome q
  dsimp only
  rw [h]
  cases found : first q with
  | none => simp [reference,found]
  | some e =>
    have small := entry_small v.index (List.mem_of_find?_eq_some found)
    have nz : BitVec.ofNat 64 e.index ≠ sentinel := by
      intro eq
      have wrong := congrArg BitVec.toNat eq
      change e.index % 2^64 = 18446744073709551615 at wrong
      omega
    simp only [Option.map_some,Option.getD_some,if_neg nz,reference,found,offset,
      BitVec.ofNat_add,BitVec.ofNat_mul]

end Libp2p.SeenFind
