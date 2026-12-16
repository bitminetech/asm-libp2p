import Proofs.GSRpcEdits
import Requirements.GSSendExt

namespace Libp2p.GSSendExt

variable {q : Request}

theorem four : word payload.length = 4 := by rw [wire]; rfl

theorem header (q : Request) : GSRpc.header (rpc q) = [6,26,4] := by
  unfold GSRpc.header GSRpc.body GSRpc.size rpc
  rw [four]
  change GSRpc.header ⟨q.heap,4,3⟩ = [6,26,4]
  rfl

theorem span (v : Valid q) (nz : place q ≠ 0) : (place q).toNat + 4 ≤ q.heap.extent := by
  rcases (GSRpc.outcome v.reserve).2.2 with h|⟨_,_,r⟩
  · exact (nz h.2.1).elim
  exact r

theorem outcome (v : Valid q) : Outcome q := by
  refine ⟨wire,header q,GSRpc.outcome v.reserve,fun nz => ⟨span v nz,?_,v.offset nz⟩⟩
  rw [v.length nz,GSRpc.lengthEq v.reserve,header]
  rfl

theorem flagSlot (v : Valid q) : GSAlloc.Slot q.heap 1216 :=
  GSAlloc.fixedSlot v.reserve.heap rfl (by decide)

theorem rpcInputs {read old : Word → Word} {p a : Word} (v : Valid q) (i : Inputs old p a q)
    (length : read (a+16) = 4) (field : read (a+24) = 3)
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

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 64) (hj : j+8 ≤ 64)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) (h : SeenFind.AtByte (p+word i) 8 a) :
    ¬SeenFind.AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,GSRpc.word,GSAlloc.word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

end Libp2p.GSSendExt
