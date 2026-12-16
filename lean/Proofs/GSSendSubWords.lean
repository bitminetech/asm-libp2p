import Proofs.GSRpcEdits
import Requirements.GSSendSub

namespace Libp2p.GSSendSub

variable {q : Request}

open GSRpc (code)

theorem wire (q : Request) :
    payload q = 8 :: (code (inner q) ++ 18 :: (code (count q) ++ (q.name ++ extras q))) := by
  unfold payload boolean EthLib.Networking.Encoding.Protobuf.encodeRecord record PBHead.wire
  rw [List.map_append,List.map_append,List.append_assoc,List.append_assoc,List.append_assoc]
  rfl

theorem wantBytes (q : Request) :
    optionBytes 3 (wants q) = if wants q then [24,1] else [] := by
  cases wants q <;> rfl

theorem sendBytes (q : Request) :
    optionBytes 4 (sends q) = if sends q then [32,1] else [] := by
  cases sends q <;> rfl

def topicSize (q : Request) := count q + 1 + word (code (count q)).length
def bodySize (q : Request) := topicSize q + flag (wants q) + flag (wants q) +
  flag (sends q) + flag (sends q)

theorem innerEq (q : Request) :
    count q + 1 + word (code (count q)).length = topicSize q := rfl

theorem extraSize (q : Request) :
    flag (wants q) + flag (wants q) + (flag (sends q) + flag (sends q)) = word (extras q).length := by
  unfold extras
  rw [wantBytes,sendBytes]
  cases wants q <;> cases sends q <;> rfl

theorem outerEq (q : Request) : bodySize q + 1 + word (code (inner q)).length = (rpc q).length := by
  change _ = word (payload q).length
  rw [wire]
  have h := extraSize q
  simp only [BitVec.add_assoc] at h
  simp only [bodySize,topicSize,BitVec.add_assoc,h]
  simp only [count,List.length_cons,List.length_append,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add]
  simp only [show (1#64) = (1 : Word) from rfl]
  have cycle (x y z : Word) : x + (y + z) = y + (x + z) := by
    rw [← BitVec.add_assoc,BitVec.add_comm x y,BitVec.add_assoc]
  simp only [BitVec.add_comm,cycle]

theorem lengthBound (v : Valid q) : (payload q).length ≤ 282 := by
  rw [wire]
  simp only [List.length_cons,List.length_append]
  have := GSRpc.codeLimit (inner q)
  have := GSRpc.codeLimit (count q)
  have : (extras q).length ≤ 4 := by
    unfold extras
    rw [wantBytes,sendBytes]
    cases wants q <;> cases sends q <;> decide
  have := v.limit
  omega

theorem actualLength (v : Valid q) : (rpc q).length.toNat = (payload q).length :=
  Nat.mod_eq_of_lt (show (payload q).length < 2^64 by have := lengthBound v; omega)

theorem span (v : Valid q) (nz : place q ≠ 0) :
    (place q).toNat + (payload q).length ≤ q.heap.extent := by
  rcases (GSRpc.outcome v.reserve).2.2 with h|⟨_,_,r⟩
  · exact (nz h.2.1).elim
  rw [actualLength v] at r
  exact r

theorem outcome (v : Valid q) : Outcome q := by
  refine ⟨wire q,GSRpc.outcome v.reserve,fun nz => ⟨span v nz,?_,v.offset nz⟩⟩
  rw [v.length nz,GSRpc.lengthEq v.reserve,actualLength v]

theorem rpcInputs {read old : Word → Word} {p a : Word} (v : Valid q) (i : Inputs old p a q)
    (length : read (a+16) = (rpc q).length) (field : read (a+24) = 1)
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

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 80) (hj : j+8 ≤ 80)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) (h : SeenFind.AtByte (p+word i) 8 a) :
    ¬SeenFind.AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,GSRpc.word,GSAlloc.word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

end Libp2p.GSSendSub
