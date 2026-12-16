import Proofs.GSSendPartialSlices
namespace Libp2p.GSSendPartial
open GSRpc (code emit emit_append)

theorem endOffset (x : Word) (f : Part) :
    x+1+word (code f.size).length+word f.bytes.length = x+word f.encode.length := by
  rw [encodeEq,wirePart,List.length_cons,List.length_append,Nat.add_comm _ 1]
  simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem partEmit {M : Type} (write : M → Word → Byte → M) (x : Word) (m : M) (f : Part) :
    emit write x m f.encode =
    emit write (x+1+word (code f.size).length)
      (emit write (x+1) (write m x (f.tag.truncate 8)) (code f.size)) f.bytes := by
  rw [encodeEq,wirePart,emit,emit_append]

theorem destinations {p x : Word} {q : Request} {f : Part}
    (out : Offsets p q x f.encode.length) :
    Target p q x ∧ Offsets p q (x+1) (code f.size).length ∧
    Offsets p q (x+1+word (code f.size).length) f.bytes.length := by
  rw [encodeEq,wirePart,List.length_cons,List.length_append] at out
  exact ⟨out.head,out.rest.split⟩

end Libp2p.GSSendPartial
