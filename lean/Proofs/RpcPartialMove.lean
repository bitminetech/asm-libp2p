import Proofs.RpcPartialLocal

namespace Libp2p.RpcPartial
open Arm64
variable {a : Args} {q : Request} {frame : Word} {m t : Memory} {pos : Nat} {f : Fields} {r : PbNext.Response}

def moved (frame : Word) (m : Memory) (q : Request) (pos : Nat) (r : PbNext.Response) :=
  (m.write64 (frame+64) (word (q.bytes.length-pos)-r.next)).write64
    (frame+56) (r.next + word (q.offset+pos))

theorem Contents.advance (h : Contents q frame m pos f) (ans : ResponseAt frame m r)
    (bound : pos + r.next.toNat ≤ q.bytes.length) :
    let t := moved frame m q pos r
    Contents q frame t (pos+r.next.toNat) f ∧
    t.read64 (frame+152) = r.key >>> 3 ∧ t.read64 (frame+168) = r.value ∧
    t.read64 (frame+176) = r.length := by
  have sub : word (q.bytes.length-pos)-r.next = word (q.bytes.length-(pos+r.next.toNat)) := by
    apply (BitVec.sub_eq_iff_eq_add).mpr
    have size : q.bytes.length-pos = q.bytes.length-(pos+r.next.toNat)+r.next.toNat := by omega
    rw [size,word,BitVec.ofNat_add]
    simp
  have add : r.next + word (q.offset+pos) = word (q.offset+(pos+r.next.toNat)) := by
    rw [BitVec.add_comm,← Nat.add_assoc,word,BitVec.ofNat_add (q.offset+pos)]
    simp
  simp only [moved,sub,add]
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · rw [readAt _ frame 56 48 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 48 _ (by decide) (by decide) (by decide),
        h.peer]
    · rw [RandomBlock.store_load] <;> rfl
    · rw [readAt _ frame 56 64 _ (by decide) (by decide) (by decide),
        RandomBlock.store_load] <;> rfl
    · rw [readAt _ frame 56 72 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 72 _ (by decide) (by decide) (by decide),
        h.group]
    · rw [readAt _ frame 56 80 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 80 _ (by decide) (by decide) (by decide),
        h.groupLen]
    · rw [readAt _ frame 56 88 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 88 _ (by decide) (by decide) (by decide),
        h.msg]
    · rw [readAt _ frame 56 96 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 96 _ (by decide) (by decide) (by decide),
        h.msgLen]
    · rw [readAt _ frame 56 104 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 104 _ (by decide) (by decide) (by decide),
        h.metadata]
    · rw [readAt _ frame 56 112 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 112 _ (by decide) (by decide) (by decide),
        h.metaLen]
    · rw [readAt _ frame 56 120 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 120 _ (by decide) (by decide) (by decide),
        h.name]
    · rw [readAt _ frame 56 128 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 128 _ (by decide) (by decide) (by decide),
        h.nameLen]
    · rw [readAt _ frame 56 136 _ (by decide) (by decide) (by decide),
        readAt _ frame 64 136 _ (by decide) (by decide) (by decide),
        h.flags]
  · rw [readAt _ frame 56 152 _ (by decide) (by decide) (by decide),
      readAt _ frame 64 152 _ (by decide) (by decide) (by decide),ans.key]
  · rw [readAt _ frame 56 168 _ (by decide) (by decide) (by decide),
      readAt _ frame 64 168 _ (by decide) (by decide) (by decide),ans.value]
  · rw [readAt _ frame 56 176 _ (by decide) (by decide) (by decide),
      readAt _ frame 64 176 _ (by decide) (by decide) (by decide),ans.size]

theorem Contents.groupAt (h : Contents q frame m pos f) (n : Nat) (v len : Word)
    (positive : 0 < v.toNat) :
    Contents q frame ((m.write64 (frame+72) (word (q.offset+n)+v)).write64
      (frame+80) len) pos ({f with group := ⟨n+v.toNat,len.toNat⟩}) := by
  have nonzero : n+v.toNat ≠ 0 := by omega
  constructor
  · rw [readAt _ frame 80 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 48 _ (by decide) (by decide) (by decide),
      h.peer]
  · rw [readAt _ frame 80 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 56 _ (by decide) (by decide) (by decide),
      h.offset]
  · rw [readAt _ frame 80 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 64 _ (by decide) (by decide) (by decide),
      h.remain]
  · rw [readAt _ frame 80 72 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> simp only [position,if_neg nonzero] <;> simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  · rw [RandomBlock.store_load] <;> simp [word]
  · rw [readAt _ frame 80 88 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 88 _ (by decide) (by decide) (by decide),
      h.msg]
  · rw [readAt _ frame 80 96 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 96 _ (by decide) (by decide) (by decide),
      h.msgLen]
  · rw [readAt _ frame 80 104 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 104 _ (by decide) (by decide) (by decide),
      h.metadata]
  · rw [readAt _ frame 80 112 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 112 _ (by decide) (by decide) (by decide),
      h.metaLen]
  · rw [readAt _ frame 80 120 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 120 _ (by decide) (by decide) (by decide),
      h.name]
  · rw [readAt _ frame 80 128 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 128 _ (by decide) (by decide) (by decide),
      h.nameLen]
  · rw [readAt _ frame 80 136 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 136 _ (by decide) (by decide) (by decide),
      h.flags]

theorem Contents.messageAt (h : Contents q frame m pos f) (n : Nat) (v len : Word)
    (positive : 0 < v.toNat) :
    Contents q frame ((m.write64 (frame+88) (word (q.offset+n)+v)).write64
      (frame+96) len) pos ({f with message := ⟨n+v.toNat,len.toNat⟩}) := by
  have nonzero : n+v.toNat ≠ 0 := by omega
  constructor
  · rw [readAt _ frame 96 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 48 _ (by decide) (by decide) (by decide),
      h.peer]
  · rw [readAt _ frame 96 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 56 _ (by decide) (by decide) (by decide),
      h.offset]
  · rw [readAt _ frame 96 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 64 _ (by decide) (by decide) (by decide),
      h.remain]
  · rw [readAt _ frame 96 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 72 _ (by decide) (by decide) (by decide),
      h.group]
  · rw [readAt _ frame 96 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 80 _ (by decide) (by decide) (by decide),
      h.groupLen]
  · rw [readAt _ frame 96 88 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> simp only [position,if_neg nonzero] <;> simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  · rw [RandomBlock.store_load] <;> simp [word]
  · rw [readAt _ frame 96 104 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 104 _ (by decide) (by decide) (by decide),
      h.metadata]
  · rw [readAt _ frame 96 112 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 112 _ (by decide) (by decide) (by decide),
      h.metaLen]
  · rw [readAt _ frame 96 120 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 120 _ (by decide) (by decide) (by decide),
      h.name]
  · rw [readAt _ frame 96 128 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 128 _ (by decide) (by decide) (by decide),
      h.nameLen]
  · rw [readAt _ frame 96 136 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 136 _ (by decide) (by decide) (by decide),
      h.flags]

theorem Contents.metadataAt (h : Contents q frame m pos f) (n : Nat) (v len : Word)
    (positive : 0 < v.toNat) :
    Contents q frame ((m.write64 (frame+104) (word (q.offset+n)+v)).write64
      (frame+112) len) pos ({f with metadata := ⟨n+v.toNat,len.toNat⟩}) := by
  have nonzero : n+v.toNat ≠ 0 := by omega
  constructor
  · rw [readAt _ frame 112 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 48 _ (by decide) (by decide) (by decide),
      h.peer]
  · rw [readAt _ frame 112 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 56 _ (by decide) (by decide) (by decide),
      h.offset]
  · rw [readAt _ frame 112 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 64 _ (by decide) (by decide) (by decide),
      h.remain]
  · rw [readAt _ frame 112 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 72 _ (by decide) (by decide) (by decide),
      h.group]
  · rw [readAt _ frame 112 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 80 _ (by decide) (by decide) (by decide),
      h.groupLen]
  · rw [readAt _ frame 112 88 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 88 _ (by decide) (by decide) (by decide),
      h.msg]
  · rw [readAt _ frame 112 96 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 96 _ (by decide) (by decide) (by decide),
      h.msgLen]
  · rw [readAt _ frame 112 104 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> simp only [position,if_neg nonzero] <;> simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  · rw [RandomBlock.store_load] <;> simp [word]
  · rw [readAt _ frame 112 120 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 120 _ (by decide) (by decide) (by decide),
      h.name]
  · rw [readAt _ frame 112 128 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 128 _ (by decide) (by decide) (by decide),
      h.nameLen]
  · rw [readAt _ frame 112 136 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 136 _ (by decide) (by decide) (by decide),
      h.flags]

theorem Contents.topicAt (h : Contents q frame m pos f) (n : Nat) (v len : Word)
    (positive : 0 < v.toNat) :
    Contents q frame ((m.write64 (frame+120) (word (q.offset+n)+v)).write64
      (frame+128) len) pos ({f with topic := ⟨n+v.toNat,len.toNat⟩}) := by
  have nonzero : n+v.toNat ≠ 0 := by omega
  constructor
  · rw [readAt _ frame 128 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 48 _ (by decide) (by decide) (by decide),
      h.peer]
  · rw [readAt _ frame 128 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 56 _ (by decide) (by decide) (by decide),
      h.offset]
  · rw [readAt _ frame 128 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 64 _ (by decide) (by decide) (by decide),
      h.remain]
  · rw [readAt _ frame 128 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 72 _ (by decide) (by decide) (by decide),
      h.group]
  · rw [readAt _ frame 128 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 80 _ (by decide) (by decide) (by decide),
      h.groupLen]
  · rw [readAt _ frame 128 88 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 88 _ (by decide) (by decide) (by decide),
      h.msg]
  · rw [readAt _ frame 128 96 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 96 _ (by decide) (by decide) (by decide),
      h.msgLen]
  · rw [readAt _ frame 128 104 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 104 _ (by decide) (by decide) (by decide),
      h.metadata]
  · rw [readAt _ frame 128 112 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 112 _ (by decide) (by decide) (by decide),
      h.metaLen]
  · rw [readAt _ frame 128 120 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> simp only [position,if_neg nonzero] <;> simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  · rw [RandomBlock.store_load] <;> simp [word]
  · rw [readAt _ frame 128 136 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 136 _ (by decide) (by decide) (by decide),
      h.flags]

end Libp2p.RpcPartial
