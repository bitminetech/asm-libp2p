import Proofs.CtlPruneBuffers

namespace Libp2p.CtlPrune

variable {a : Args} {n i j : Nat}

theorem cursorParts (a : Args) (n : Nat) :
    a.chunk n + word (next a.q n).offset = a.cursor n := by
  unfold Args.chunk Args.cursor Args.source next
  dsimp only
  rw [BitVec.add_assoc,BitVec.add_assoc,word,← BitVec.ofNat_add,← BitVec.ofNat_add]
  congr 2
  omega

theorem cursorMove (a : Args) (n j : Nat) :
    a.cursor n + word j = a.cursor (n+j) := by
  rw [Args.cursor,Args.cursor,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem cursorOffset (g : Geometry a) (n : Nat) :
    a.cursor n &&& 7 = word (next a.q n).offset := by
  have aligned := g.aligned a.input (a.q.offset+a.q.input.length) (by simp [Args.buffers])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (a.cursor n).toNat &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [Args.cursor, Args.source, word, BitVec.toNat_add, BitVec.toNat_ofNat,next]
  omega

theorem highBits (x : Word) : (x &&& 0xfffffffffffffff8) + (x &&& 7) = x := by
  have bound := x.isLt
  have hi : (x.toNat &&& 18446744073709551608) / 8 = x.toNat / 8 := by
    rw [show 8 = 2^3 by decide, Nat.and_div_two_pow]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 61) (by omega)
  have lo : (x.toNat &&& 18446744073709551608) % 8 = 0 := by
    rw [show 8 = 2^3 by decide,Nat.and_mod_two_pow]
    exact Nat.and_zero _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_and]
  change ((x.toNat &&& 18446744073709551608) + (x.toNat &&& (2^3-1))) % 2^64 = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem cursorChunk (g : Geometry a) (n : Nat) :
    a.cursor n &&& 0xfffffffffffffff8 = a.chunk n := by
  apply (BitVec.add_left_inj (a.cursor n &&& 7)).mp
  rw [highBits,cursorOffset g,cursorParts]

theorem fieldByte (a : Args) (n j : Nat) :
    PbNext.byteAt (next a.q n) j = PbNext.byteAt a.q.toRequest (n+j) := by
  simp only [PbNext.byteAt,next,List.getElem?_drop]

theorem decoderFields {read : Word → Word} {byte : Word → BitVec 8} {io : Word}
    (data : Inputs a read byte) (offset : read io = word (next a.q n).offset)
    (size : read (io+8) = word (a.q.input.length-n)) :
    PbNext.Inputs byte read (a.chunk n) io (next a.q n) := by
  refine ⟨offset,by simpa [next] using size,?_⟩
  intro j hj
  simp only [next,List.length_drop] at hj
  rw [PbNext.source,cursorParts,cursorMove,fieldByte]
  exact data.payload _ (by omega)

theorem cursorAdvance (a : Args) (n : Nat) (r : PbNext.Response) :
    a.cursor n + r.next = a.cursor (n+r.next.toNat) := by
  rw [← cursorMove]; simp [word]

theorem remaining (n len : Nat) (x : Word) (ok : n+x.toNat ≤ len) :
    word (len-n) - x = word (len-(n+x.toNat)) := by
  have eq : len - n = (len-(n+x.toNat))+x.toNat := by omega
  rw [eq,word,BitVec.ofNat_add]; simp; exact BitVec.add_sub_cancel _ _

end Libp2p.CtlPrune
