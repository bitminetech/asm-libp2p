import Proofs.CtlPruneAddress
import Proofs.RpcPartialScan
import Proofs.RpcPartialBuffers

namespace Libp2p.RpcPartial

variable {a : Args} {n i : Nat} {m u : Arm64.Memory}

theorem cursorOffset (q : Request) (n : Nat) :
    word (q.offset+n) &&& 7 = word (current q n).offset := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [current,field,word,BitVec.toNat_ofNat]
  omega

theorem cursorParts (g : Geometry a) (n : Nat) :
    a.chunk n + word (current a.q n).offset = a.cursor n := by
  have aligned := g.aligned a.state a.extent (by simp [Args.buffers])
  have lo : a.cursor n &&& 7 = word (current a.q n).offset := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change _ &&& (2^3-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp only [Args.cursor,current,field,word,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [← lo]
  exact CtlPrune.highBits _

theorem Geometry.fit (g : Geometry a) : a.q.offset + a.q.bytes.length < 2^64 :=
  Nat.lt_of_le_of_lt g.packet g.small

theorem decoderFields {io : Word} (g : Geometry a)
    (data : Inputs a m.read64 m.read8) (untouched : Untouched a m u)
    (offset : u.read64 io = word (current a.q n).offset)
    (size : u.read64 (io+8) = word (a.q.bytes.length-n)) :
    PbNext.Inputs u.read8 u.read64 (a.chunk n) io (current a.q n) := by
  refine ⟨offset,by simpa [current,field] using size,?_⟩
  intro j hj
  simp only [current,field,List.length_drop] at hj
  have inside : n+j < a.q.bytes.length := by omega
  rw [PbNext.source,cursorParts g]
  have ptr : a.cursor n + word j = a.state + word a.q.offset + word (n+j) := by
    simp [Args.cursor,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [ptr,untouched _ (Args.data_of (p:=a.state) (n:=a.extent) (by simp [Args.buffers])
    (covers.slice (i:=a.q.offset) (n:=a.q.bytes.length) ⟨n+j,inside,rfl⟩ g.packet)),data.bytes _ inside]
  simp [PbNext.byteAt,current,field,List.getElem?_drop]

end Libp2p.RpcPartial
