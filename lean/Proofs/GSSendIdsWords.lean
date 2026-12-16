import Proofs.GSRpcEdits
import Requirements.GSSendIds

namespace Libp2p.GSSendIds

variable {q : Request}

open GSRpc (code)

theorem tagNZ (f : Part) : f.tag ≠ 0 := by
  cases f with
  | mk field off bs declared => cases field <;> simp [Part.tag, Field.number] <;> decide

theorem encodeEq (f : Part) : f.encode = wirePart f := by
  unfold Part.encode PBHead.wire
  rw [List.map_append,List.append_assoc]
  cases f with
  | mk field off bs declared => cases field <;> rfl

theorem wire (q : Request) : payload q = q.parts.flatMap wirePart := by
  rw [payload,pack,funext encodeEq]

theorem envelopeEq (v : Valid q) :
    ∃ k xs, q.parts = control k xs :: xs ∧ Ordered k xs ∧ payload q = envelope k xs := by
  obtain ⟨k,xs,h,ok,_⟩ := v.ordered
  refine ⟨k,xs,h,ok,?_⟩
  simp [payload,h,pack,control,Part.encode,envelope]

theorem partCount (v : Valid q) : q.parts.length ≤ 8194 := by
  obtain ⟨k,xs,h,ok,_⟩ := v.ordered
  rw [h,List.length_cons]
  cases k <;> simp only [Ordered] at ok
  · obtain ⟨topic,ids,rfl,_,_,_,bound,_⟩ := ok
    simp only [List.length_cons]
    omega
  · have := ok.2.1
    omega
  · have := ok.2.1
    omega

theorem bodyLength (v : Valid q) (f : Part) (hf : f ∈ q.parts) :
    (f.offset = 0 → f.bytes = []) ∧ (f.offset ≠ 0 → f.size = word f.bytes.length) := by
  obtain ⟨k,xs,h,ok,body⟩ := v.ordered
  rw [h,List.mem_cons] at hf
  rcases hf with rfl|hf
  · simp [control]
  obtain ⟨ne,len⟩ := body f hf
  exact ⟨fun h => (ne h).elim,fun _ => congrArg word len⟩

theorem packBound (xs : List Part) (v : ∀ f ∈ xs, f.bytes.length ≤ 256) :
    (pack xs).length ≤ xs.length * (256+11) := by
  induction xs with
  | nil => simp [pack]
  | cons f fs ih =>
    have hi := ih (fun g h => v g (List.mem_cons_of_mem _ h))
    have hf := v f (by simp)
    have hc := GSRpc.codeLimit f.size
    change (f.encode ++ pack fs).length ≤ _
    rw [encodeEq,wirePart,List.length_append, List.length_cons,List.length_append,List.length_cons]
    omega

theorem lengthBound (v : Valid q) : (payload q).length ≤ 8194 * (256 + 11) := by
  exact Nat.le_trans (packBound _ v.limit) (Nat.mul_le_mul_right _ (partCount v))

theorem actualLength (v : Valid q) : (rpc q).length.toNat = (payload q).length :=
  Nat.mod_eq_of_lt (show (payload q).length < 2^64 by have := lengthBound v; omega)

theorem span (v : Valid q) (nz : place q ≠ 0) :
    (place q).toNat + (payload q).length ≤ q.heap.extent := by
  rcases (GSRpc.outcome v.reserve).2.2 with h|⟨_,_,r⟩
  · exact (nz h.2.1).elim
  rw [actualLength v] at r
  exact r

theorem outcome (v : Valid q) : Outcome q := by
  refine ⟨envelopeEq v,wire q,GSRpc.outcome v.reserve,fun nz => ⟨span v nz,?_,v.offset nz⟩⟩
  rw [v.length nz,GSRpc.lengthEq v.reserve,actualLength v]

theorem rpcInputs {read old : Word → Word} {p a : Word} (v : Valid q) (i : Inputs old p a q)
    (length : read (a+16) = (rpc q).length) (field : read (a+24) = 3)
    (same : ∀ j, GSAlloc.Slot q.heap j → read (p+word j) = old (p+word j)) :
    GSRpc.Inputs read p a (rpc q) := by
  have h : GSAlloc.Valid q.heap := v.reserve.heap
  refine ⟨length,field,(same _ (GSAlloc.offSlot h)).trans i.start,
    (same _ (GSAlloc.sizeSlot h)).trans i.capacity,(same _ (GSAlloc.usageSlot h)).trans i.used,?_,?_⟩
  · exact fun k l g => (same _ (GSAlloc.headSlot h g)).trans (i.first k l g)
  intro k l g pos f
  exact (same _ (GSAlloc.blockSlots h (h.free k l g pos f).1).2.1).trans (i.next _ l g _ f)

theorem pushInputs {read : Word → Word} {p a : Word} (v : Valid q) (nz : place q ≠ 0)
    (i : Metadata read p q.push) (offset : read a = GSRpc.chunk (rpc q))
    (peer : read (a+8) = word q.push.peer) : GSPush.Inputs read p a q.push :=
  ⟨⟨offset.trans (v.offset nz).symm,i.heap⟩,peer,i.tag,i.flags,i.outbound,i.table,
    i.queued,i.limit,i.tail,i.length⟩

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 72) (hj : j+8 ≤ 72)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) (h : SeenFind.AtByte (p+word i) 8 a) :
    ¬SeenFind.AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,GSRpc.word,GSAlloc.word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

end Libp2p.GSSendIds
