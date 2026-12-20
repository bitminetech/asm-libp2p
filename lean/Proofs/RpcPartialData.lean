import Proofs.RpcPartialLocal
import Proofs.RpcPartialBytes

namespace Libp2p.RpcPartial
open Arm64
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {a : Args} {q : Request} {frame x p : Word} {m t : Memory} {f : Fields}
variable {bs : List UInt8}

theorem AtBytes.iff :
    AtBytes m x bs ↔ ∀ j < bs.length, m.read8 (x+word j) = (bs[j]?.getD 0).toBitVec := by
  induction bs generalizing x with
  | nil => simp [AtBytes]
  | cons b bs ih =>
    rw [AtBytes,ih]
    constructor
    · rintro ⟨h,k⟩ (_|j) hj
      · simpa [word] using h
      · simpa [word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (1#64) (BitVec.ofNat 64 j)] using k j (Nat.lt_of_succ_lt_succ hj)
    · intro h
      refine ⟨by simpa [word] using h 0 (Nat.succ_pos _),?_⟩
      intro j hj
      simpa [word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (1#64) (BitVec.ofNat 64 j)] using h (j+1) (Nat.succ_lt_succ hj)

theorem wroteBytes (m : Memory) (p : Word) (bs : List UInt8) :
    Except m (storeBytes Memory.write8 m p bs) (covers p bs.length) := by
  induction bs generalizing p m with
  | nil => intro x _; rfl
  | cons b bs ih =>
    intro x outside
    have ne : x ≠ p := fun h => outside (h.symm ▸ covers.head _)
    rw [storeBytes,ih _ _ x (fun a => outside a.succ)]
    simp [Memory.read8,Memory.write8,ne]

theorem wroteName (m : Memory) (p : Word) (bs : List UInt8) (fit : bs.length < 2^64) :
    AtBytes (storeBytes Memory.write8 m p bs) p bs := by
  induction bs generalizing p m with
  | nil => trivial
  | cons b bs ih =>
    rw [storeBytes,AtBytes]
    refine ⟨?_,ih _ _ (Nat.lt_of_succ_lt fit)⟩
    have away : ¬covers (p+1) bs.length p := by
      rintro ⟨j,hj,eq⟩
      have ep : p+word 0 = p+word 1+word j := by simpa [word] using eq
      exact separateOffsets (m:=1) (n:=bs.length) (i:=0) (j:=1) p (by decide)
        (by rw [List.length_cons] at fit; omega) (.inl (by decide)) _ ⟨0,by decide,by simp [word]⟩ ⟨j,hj,ep⟩
    rw [wroteBytes _ _ _ _ away]
    simp [Memory.read8,Memory.write8]

theorem keyBytes (q : Request) (f : Fields) :
    (EthLib.Base.readBytes (query q f).buffer 0 (query q f).raw
       (by simpa using (query q f).fits)).toList = topic q f := by
  apply List.ext_getElem
  · simp [query]
  intro j h hj
  simp [EthLib.Base.readBytes,query,ByteArray.getElem_eq_getElem_data,List.getElem_append_left]

theorem keyName (q : Request) (f : Fields) :
    TopicFind.name (query q f) =
    TopicFind.tag (Hash.digest (topic q f)) ++ (topic q f).map UInt8.toBitVec := by
  rw [TopicFind.name,keyBytes]

theorem keepStored {xs : List Byte} (h : TopicFind.Stored m.read8 p xs)
    (same : Unchanged m t p xs.length) : TopicFind.Stored t.read8 p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [TopicFind.Stored] at h ⊢
    exact ⟨(same _ ⟨0,Nat.succ_pos _,by simp [word]⟩).trans h.1,ih h.2 (fun _ r => same _ r.succ)⟩

theorem storedBody (h : AtBytes m p bs) : TopicFind.Stored m.read8 p (bs.map UInt8.toBitVec) := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [AtBytes] at h
    rw [List.map_cons,TopicFind.Stored]
    exact ⟨h.1,ih h.2⟩

theorem tagged (v : Word) (h : AtBytes m (frame+208) bs) (lim : bs.length ≤ 256) :
    TopicFind.Stored (m.write64 (frame+200) v).read8 (frame+200)
      (TopicFind.tag v ++ bs.map UInt8.toBitVec) := by
  have body := storedBody (h.congr (keepStore _ v (separateOffsets (i:=200) (j:=208)
    frame (by decide) (by omega) (.inl (by decide)))))
  have tag : TopicFind.tag v = [
    v.extractLsb' 0 8,v.extractLsb' 8 8,v.extractLsb' 16 8,v.extractLsb' 24 8,
    v.extractLsb' 32 8,v.extractLsb' 40 8,v.extractLsb' 48 8,v.extractLsb' 56 8] := by rfl
  rw [tag]
  simp only [List.cons_append,List.nil_append,TopicFind.Stored,BitVec.add_assoc,BitVec.reduceAdd]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,body⟩
  all_goals simp [Memory.write64,Memory.read8,Memory.write8,BitVec.add_assoc]

theorem keepRows {entries : List TopicFind.Entry}
    (sizes : ∀ e ∈ entries, e.data.size = 256)
    (h : TopicFind.TableAt m.read64 m.read8 p entries)
    (same : Unchanged m t p (entries.length*456)) :
    TopicFind.TableAt t.read64 t.read8 p entries := by
  induction entries generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [TopicFind.TableAt] at h ⊢
    rw [List.length_cons] at same
    have len : b.name.length ≤ 264 := by
      have eq := sizes b (by simp)
      have fit := b.fits
      unfold TopicFind.Entry.name
      split
      · simp [TopicFind.tag];omega
      · simp
    refine ⟨((same.part (i:=16) (k:=8) (by omega)).whole).trans h.1,
      (Unchanged.whole (fun x hx => same x (hx.within (by omega)))).trans h.2.1,
      keepStored h.2.2.1 (same.part (i:=24) (by omega)),
      ih (fun e he => sizes e (by simp [he])) h.2.2.2 (same.part (i:=456) (by omega))⟩

end Libp2p.RpcPartial
