import Proofs.RpcMsgAddress

namespace Libp2p.RpcMsg
open Arm64
set_option maxHeartbeats 3000000

def position (q : Request) (s : Slice) : Word :=
  if s.start = 0 then 0 else word (q.offset+s.start)

structure Contents (q : Request) (frame : Word) (m : Memory) (pos : Nat) (f : Fields) : Prop where
  peer : m.read64 (frame+48) = handle q
  offset : m.read64 (frame+56) = word (q.offset+pos)
  remain : m.read64 (frame+64) = word (q.bytes.length-pos)
  data : m.read64 (frame+72) = position q f.payload
  dataLen : m.read64 (frame+80) = word f.payload.size
  flag : m.read64 (frame+88) = f.signing
  name : m.read64 (frame+120) = position q f.topic
  nameLen : m.read64 (frame+128) = word f.topic.size

structure ResponseAt (frame : Word) (m : Memory) (r : PbNext.Response) : Prop where
  found : m.read64 (frame+144) = r.found
  key : m.read64 (frame+152) = r.key >>> 3
  wire : m.read64 (frame+160) = r.key &&& 7
  value : m.read64 (frame+168) = r.value
  size : m.read64 (frame+176) = r.length
  step : m.read64 (frame+184) = r.next

def Workspace (a : Args) (frame : Word) :=
  ∀ i : Nat, 48 ≤ i → i < 624 → i % 8 = 0 → ∀ x, covers (frame+word i) 8 x → ¬a.data x

variable {a : Args} {q : Request} {frame : Word} {m t : Memory} {pos : Nat} {f : Fields}

theorem Workspace.write (w : Workspace a frame) (m : Memory) (i : Nat)
    (lo : 48 ≤ i) (hi : i < 624) (al : i % 8 = 0) (v : Word) :
    Untouched a m (m.write64 (frame+word i) v) :=
  fun x hx => Except.store _ _ _ _ (fun h => w i lo hi al x h hx)

theorem readSlot (m : Memory) (p : Word) (i j : Nat) (v : Word)
    (hi : i+8 ≤ 2^64) (hj : j+8 ≤ 2^64)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.write64 (p+word i) v).read64 (p+word j) = m.read64 (p+word j) :=
  (keepStore _ _ (separateOffsets p hi hj apart)).whole

theorem Contents.congr (h : Contents q frame m pos f)
    (eq : ∀ j : Nat, 48 ≤ j → j ≤ 136 → j % 8 = 0 →
      t.read64 (frame+word j) = m.read64 (frame+word j)) : Contents q frame t pos f := by
  constructor
  · exact (eq 48 (by decide) (by decide) (by decide)).trans h.peer
  · exact (eq 56 (by decide) (by decide) (by decide)).trans h.offset
  · exact (eq 64 (by decide) (by decide) (by decide)).trans h.remain
  · exact (eq 72 (by decide) (by decide) (by decide)).trans h.data
  · exact (eq 80 (by decide) (by decide) (by decide)).trans h.dataLen
  · exact (eq 88 (by decide) (by decide) (by decide)).trans h.flag
  · exact (eq 120 (by decide) (by decide) (by decide)).trans h.name
  · exact (eq 128 (by decide) (by decide) (by decide)).trans h.nameLen

theorem Contents.work (h : Contents q frame m pos f) (k : Nat)
    (lo : 144 ≤ k) (hi : k < 624) (v : Word) :
    Contents q frame (m.write64 (frame+word k) v) pos f := by
  apply h.congr
  intro j _ hj _
  exact readSlot _ _ _ _ _ (by omega) (by omega) (.inr (by omega))

theorem readAt (m : Memory) (p i j v : Word)
    (hi : i.toNat+8 ≤ 2^64) (hj : j.toNat+8 ≤ 2^64)
    (apart : i.toNat+8 ≤ j.toNat ∨ j.toNat+8 ≤ i.toNat) :
    (m.write64 (p+i) v).read64 (p+j) = m.read64 (p+j) := by
  simpa only [word,BitVec.ofNat_toNat,BitVec.setWidth_eq] using readSlot m p i.toNat j.toNat v hi hj apart

theorem initialContents (frame : Word) (m : Memory) (q : Request) :
    let t := m.write64 (frame+48) (handle q)
    let t := t.write64 (frame+56) (word q.offset)
    let t := t.write64 (frame+64) (word q.bytes.length)
    let t := t.write64 (frame+72) 0
    let t := t.write64 (frame+80) 0
    let t := t.write64 (frame+88) 0
    let t := t.write64 (frame+120) 0
    let t := t.write64 (frame+128) 0
    Contents q frame t 0 {} := by
  dsimp only
  constructor
  · rw [readAt _ frame 128 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 80 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 64 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 56 48 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> rfl
  · rw [readAt _ frame 128 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 80 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 56 _ (by decide) (by decide) (by decide),
      readAt _ frame 64 56 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> rfl
  · rw [readAt _ frame 128 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 80 64 _ (by decide) (by decide) (by decide),
      readAt _ frame 72 64 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> rfl
  · rw [readAt _ frame 128 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 80 72 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> rfl
  · rw [readAt _ frame 128 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 88 80 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> rfl
  · rw [readAt _ frame 128 88 _ (by decide) (by decide) (by decide),
      readAt _ frame 120 88 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> rfl
  · rw [readAt _ frame 128 120 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load] <;> rfl
  · rw [RandomBlock.store_load] <;> rfl

theorem Contents.answer (h : Contents q frame m pos f) (r : PbNext.Response) :
    let t := PbNext.layout Memory.write64 m (frame+144) r
    Contents q frame t pos f ∧ ResponseAt frame t r := by
  simp only [PbNext.layout,BitVec.add_assoc,show (144:Word)+8 = 152 from rfl,show (144:Word)+16 = 160 from rfl,show (144:Word)+24 = 168 from rfl,show (144:Word)+32 = 176 from rfl,show (144:Word)+40 = 184 from rfl]
  refine ⟨?_,?_⟩
  · exact ((((((h.work 144 (by decide) (by decide) _).work 152 (by decide) (by decide) _).work 160 (by decide) (by decide) _).work 168 (by decide) (by decide) _).work 176 (by decide) (by decide) _).work 184 (by decide) (by decide) _)
  constructor
  · rw [readAt _ frame 184 144 _ (by decide) (by decide) (by decide),
      readAt _ frame 176 144 _ (by decide) (by decide) (by decide),
      readAt _ frame 168 144 _ (by decide) (by decide) (by decide),
      readAt _ frame 160 144 _ (by decide) (by decide) (by decide),
      readAt _ frame 152 144 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [readAt _ frame 184 152 _ (by decide) (by decide) (by decide),
      readAt _ frame 176 152 _ (by decide) (by decide) (by decide),
      readAt _ frame 168 152 _ (by decide) (by decide) (by decide),
      readAt _ frame 160 152 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [readAt _ frame 184 160 _ (by decide) (by decide) (by decide),
      readAt _ frame 176 160 _ (by decide) (by decide) (by decide),
      readAt _ frame 168 160 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [readAt _ frame 184 168 _ (by decide) (by decide) (by decide),
      readAt _ frame 176 168 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [readAt _ frame 184 176 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [RandomBlock.store_load]

end Libp2p.RpcMsg
