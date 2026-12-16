import Requirements.GSRpc
import Proofs.VarintPut
import Proofs.GSAllocWords

namespace Libp2p.GSRpc
set_option maxHeartbeats 1600000
variable {q : Request}

inductive Encoding : Word → List Byte → Prop where
  | last (w : Word) (small : w < 128) : Encoding w [w.truncate 8]
  | more (w : Word) (large : ¬w < 128) {tail : List Byte} (rest : Encoding (w >>> 7) tail) :
      Encoding w ((w ||| 128).truncate 8 :: tail)

theorem Encoding.ne {w xs} (e : Encoding w xs) : xs ≠ [] := by cases e <;> simp

theorem encoding (w : Word) : Encoding w (code w) := by
  have go (fuel : Nat) (x : Word) (pos : 0 < fuel) (fit : x.toNat < 128^fuel) :
      Encoding x (VarintPut.machineBytes fuel x) := by
    induction fuel generalizing x with
    | zero => omega
    | succ n ih =>
      rw [VarintPut.machineBytes]
      split
      next h => exact .last _ h
      next h =>
        refine .more _ h (ih _ ?_ ?_)
        · cases n
          · simp at fit; omega
          · omega
        rw [VarintPut.shift_ethlib]
        rw [Nat.pow_succ] at fit
        omega
  unfold code
  rw [← VarintPut.machineBytes_eq_reference]
  exact go 10 w (by decide) (Nat.lt_of_lt_of_le w.isLt (by decide))

theorem codeLimit (w : Word) : (code w).length ≤ 10 := by
  rw [code,List.length_map]
  exact VarintPut.reference_length_le _

theorem zeroShift (x : Word) : x >>> 7 = 0 ↔ x < 128 := by
  rw [← BitVec.toNat_inj,VarintPut.shift_ethlib,BitVec.lt_def]
  change x.toNat / 128 = 0 ↔ x.toNat < 128
  omega

theorem keyBytes (v : Valid q) :
    (EthLib.Networking.Encoding.Protobuf.encodeKey (UInt64.ofBitVec q.field).toNat 2).map UInt8.toBitVec =
      [(tag q).truncate 8] := by
  unfold tag
  rcases v.field with h|h|h|h <;> rw [h] <;> decide +kernel

theorem headerEq (v : Valid q) :
    header q = code (body q) ++ (tag q).truncate 8 :: code q.length := by
  rw [header,PBHead.wire,List.map_append,keyBytes v]
  rfl

theorem sizeEq (v : Valid q) : size q = 1 + (code q.length).length + q.length.toNat := by
  have k := congrArg List.length (keyBytes v)
  rw [List.length_map,List.length_singleton] at k
  rw [size,PBSize.size,List.length_append,k,code,List.length_map]
  rfl

theorem bodyEq (v : Valid q) : q.length + 1 + word (code q.length).length = body q := by
  rw [body,sizeEq v,Nat.add_comm _ q.length.toNat]
  simp [word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem totalEq (q : Request) : body q + word (code (body q)).length = word (total q) := by
  simp [body,total,word,GSAlloc.word,BitVec.ofNat_add]

theorem lengthEq (v : Valid q) : total q = (header q).length + q.length.toNat := by
  rw [total,headerEq v,List.length_append,List.length_cons]
  have := sizeEq v
  omega

theorem headerLimit (v : Valid q) : (header q).length ≤ 21 := by
  rw [headerEq v,List.length_append,List.length_cons]
  have := codeLimit q.length
  have := codeLimit (body q)
  omega

theorem outcome (v : Valid q) : Outcome q := by
  have heap := GSAlloc.outcome v.heap
  refine ⟨heap,lengthEq v,?_⟩
  rcases heap with ⟨none,failed⟩|⟨k,pos,target,av,lo,lt,fit,_,_,_,ok⟩
  · have z : chunk q = 0 := by rw [chunk,failed]; rfl
    exact .inl ⟨z,by rw [place,if_pos z],none⟩
  have first : chunk q = word (GSAlloc.payload q.heap pos) := by rw [chunk,ok]; rfl
  have b := (v.heap.free k av.1 av.2.1 pos av.2.2.2).1
  have extent := v.heap.extent
  have space : GSAlloc.payload q.heap pos + 24 + (header q).length + q.length.toNat ≤ q.heap.extent := by
    have cap := b.2.2.2
    have fit' := av.2.2.1
    rw [GSAlloc.fits,v.bytes,lengthEq v] at fit'
    unfold GSAlloc.payload GSAlloc.Request.extent
    omega
  have exactChunk : (chunk q).toNat = GSAlloc.payload q.heap pos := by
    rw [first]; exact GSAlloc.exactWord (by omega)
  have nz : chunk q ≠ 0 := by
    intro z
    rw [z] at exactChunk
    simp [GSAlloc.payload] at exactChunk
  have atPlace : (place q).toNat = (chunk q).toNat + 24 + (header q).length := by
    rw [place,if_neg nz]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,word,GSAlloc.word,show (24 : Word).toNat = 24 from rfl]
    omega
  exact .inr ⟨nz,atPlace,by omega⟩

theorem span (v : Valid q) (nz : chunk q ≠ 0) :
    (chunk q).toNat + 24 + (header q).length ≤ q.heap.extent := by
  rcases (outcome v).2.2 with h|⟨_,hp,hr⟩
  · exact (nz h.1).elim
  omega

theorem emit_append {M : Type} (write : M → Word → Byte → M) (p : Word) (m : M) (xs ys : List Byte) :
    emit write p m (xs ++ ys) = emit write (p + word xs.length) (emit write p m xs) ys := by
  induction xs generalizing p m with
  | nil => simp [word,GSAlloc.word,emit]
  | cons x xs ih =>
    rw [List.cons_append,emit,ih,List.length_cons,emit,Nat.add_comm xs.length 1]
    simp [word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

end Libp2p.GSRpc
