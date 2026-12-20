import Models.RpcPartialCursor
import Proofs.FieldBytesReference
import Proofs.RpcPartialGeometry
import Proofs.TopicFindReference

namespace Libp2p.RpcPartial

variable {q : Request} {a : Args} {n fuel : Nat} {f g : Fields} {r : PbNext.Response}

theorem currentValid (fit : q.offset + q.bytes.length < 2^64) (h : n ≤ q.bytes.length) :
    PbNext.Valid (current q n) := by
  constructor
  · exact Nat.mod_lt _ (by decide)
  · simp only [current,field,List.length_drop]
    have := Nat.mod_le (q.offset+n) 8
    omega

theorem advances (fit : q.offset + q.bytes.length < 2^64) (h : n ≤ q.bytes.length)
    (ok : (reply q n).found = 1) :
    0 < (reply q n).next.toNat ∧ n+(reply q n).next.toNat ≤ q.bytes.length ∧
      ((reply q n).key &&& 7 = 2 → 0 < (reply q n).value.toNat ∧
        (reply q n).value.toNat + (reply q n).length.toNat = (reply q n).next.toNat) := by
  let req : FieldBytes.Request := ⟨current q n,0⟩
  have same : reply q n = FieldBytes.readField req 0 := by
    unfold reply PbNext.reference
    split
    · simp_all [PbNext.empty, reply, PbNext.reference]
    · simp [FieldBytes.readField,req]
      cases VarintGet.reference (current q n).input <;> rfl
  have adv := FieldBytes.advance (q:=req) (n:=0) (currentValid fit h) (Nat.zero_le _)
  rw [← same] at adv
  obtain ⟨pos,lim,payload⟩ := adv ok
  simp only [req,current,field,List.length_drop] at lim
  exact ⟨pos,by omega,payload⟩

def Inside (n : Nat) (s : Slice) :=
  s.start + s.size ≤ n ∧ (s.start = 0 → s.size = 0)

structure Bounded (n : Nat) (f : Fields) : Prop where
  topic : Inside n f.topic
  group : Inside n f.group
  message : Inside n f.message
  metadata : Inside n f.metadata

theorem Inside.extend {s : Slice} (h : Inside n s) (k : Nat) : Inside (n+k) s :=
  ⟨Nat.le_add_right_of_le h.1,h.2⟩

theorem Bounded.empty : Bounded 0 {} := by
  constructor <;> exact ⟨Nat.le_refl 0,fun _ => rfl⟩

theorem Bounded.next (h : Bounded n f)
    (valid : r.key &&& 7 = 2 → 0 < r.value.toNat ∧ r.value.toNat + r.length.toNat = r.next.toNat) :
    Bounded (n+r.next.toNat) (update f n r) := by
  have more : Bounded (n+r.next.toNat) f :=
    ⟨h.topic.extend _,h.group.extend _,h.message.extend _,h.metadata.extend _⟩
  unfold update
  split
  · rename_i kind
    obtain ⟨pos,eq⟩ := valid kind
    have safe : Inside (n+r.next.toNat) ⟨n+r.value.toNat,r.length.toNat⟩ := by
      simp only [Inside]
      omega
    dsimp only
    split
    · exact ⟨safe,more.group,more.message,more.metadata⟩
    split
    · exact ⟨more.topic,safe,more.message,more.metadata⟩
    split
    · exact ⟨more.topic,more.group,safe,more.metadata⟩
    split
    · exact ⟨more.topic,more.group,more.message,safe⟩
    exact more
  exact more

theorem parseBounded (fit : q.offset + q.bytes.length < 2^64)
    (pos : n ≤ q.bytes.length) (bounds : Bounded n f)
    (parsed : parse q.offset q.bytes fuel n f = some g) :
    Bounded q.bytes.length g := by
  induction fuel generalizing n f with
  | zero => contradiction
  | succ fuel ih =>
    rw [parse] at parsed
    split at parsed
    · cases parsed
      obtain ⟨a,b,c,d⟩ := bounds
      exact ⟨⟨Nat.le_trans a.1 pos,a.2⟩,⟨Nat.le_trans b.1 pos,b.2⟩,⟨Nat.le_trans c.1 pos,c.2⟩,⟨Nat.le_trans d.1 pos,d.2⟩⟩
    split at parsed
    · rename_i ok
      obtain ⟨_,le,valid⟩ := advances fit pos ok
      exact ih le (bounds.next valid) parsed
    contradiction

theorem fieldsBounded (fit : q.offset + q.bytes.length < 2^64) (h : fields q = some f) :
    Bounded q.bytes.length f :=
  parseBounded fit (Nat.zero_le _) Bounded.empty h

theorem topic_length (h : Bounded q.bytes.length f) : (topic q f).length = f.topic.size := by
  have := h.topic.1
  simp only [topic,List.length_take,List.length_drop]
  omega

theorem queryValid (h : Geometry a) (b : Bounded a.q.bytes.length f) (lim : f.topic.size ≤ 256) :
    TopicFind.Valid (query a.q f) := by
  refine ⟨h.header,h.tableAligned,h.small,h.table,h.limit,?_,h.rows⟩
  simp [query,ByteArray.size,topic_length b]
  omega

private theorem lookup_limit (r : TopicFind.Request) (es : List TopicFind.Entry) (i : Nat)
    (ok : TopicFind.lookup r i es ≠ -1) : (TopicFind.lookup r i es).toNat < i + es.length := by
  induction es generalizing i with
  | nil => exact False.elim (ok rfl)
  | cons e es ih =>
    rw [TopicFind.lookup] at ok ⊢
    split
    · rw [BitVec.toNat_ofNat,List.length_cons]
      have := Nat.mod_le i (2^64)
      omega
    · rename_i ne
      rw [if_neg ne] at ok
      have := ih (i+1) ok
      rw [List.length_cons]
      omega

theorem index_limit (ok : index q f ≠ -1) : (index q f).toNat < q.entries.length := by
  simpa only [Nat.zero_add] using lookup_limit (query q f) q.entries 0 ok

end Libp2p.RpcPartial
