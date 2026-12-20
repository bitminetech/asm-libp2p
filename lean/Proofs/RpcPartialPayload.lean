import Proofs.RpcPartialKey

namespace Libp2p.RpcPartial
open Arm64
set_option maxHeartbeats 3500000

def selectedMsg (q : Request) (f : Fields) := message q f (index q f)
def dropMsg (q : Request) (f : Fields) :=
  index q f = -1 ∨ q.topicFlags (index q f).toNat &&& 4 = 0
instance (q : Request) (f : Fields) : Decidable (dropMsg q f) := by unfold dropMsg;infer_instance

def filtered (frame : Word) (q : Request) (f : Fields) (m : Memory) :=
  let m := if index q f = -1 then m else m.write64 (frame+136) (flags q (index q f))
  if dropMsg q f then m.write64 (frame+96) 0 else m

structure Payload (q : Request) (frame : Word) (m : Memory) (f : Fields) : Prop where
  peer : m.read64 (frame+48) = handle q
  group : m.read64 (frame+72) = word (q.offset+f.group.start)
  glen : m.read64 (frame+80) = word f.group.size
  msg : (selectedMsg q f).size ≠ 0 → m.read64 (frame+88) = word (q.offset+(selectedMsg q f).start)
  mlen : m.read64 (frame+96) = word (selectedMsg q f).size
  metaOffset : f.metadata.size ≠ 0 → m.read64 (frame+104) = word (q.offset+f.metadata.start)
  xlen : m.read64 (frame+112) = word f.metadata.size
  size : m.read64 (frame+128) = word f.topic.size
  flagsAt : m.read64 (frame+136) = flags q (index q f)

  name : AtBytes m (frame+208) (topic q f)

variable {a : Args} {q : Request} {f : Fields} {m n : Memory} {frame : Word}

theorem Payload.keep (h : Payload q frame m f) (lim : f.topic.size ≤ 256)
    (b : Bounded q.bytes.length f) (safe : Unchanged m n frame 464) :
    Payload q frame n f := by
  constructor
  · exact ((safe.part (i:=48) (k:=8) (by decide)).whole).trans h.peer
  · exact ((safe.part (i:=72) (k:=8) (by decide)).whole).trans h.group
  · exact ((safe.part (i:=80) (k:=8) (by decide)).whole).trans h.glen
  · intro nz; exact ((safe.part (i:=88) (k:=8) (by decide)).whole).trans (h.msg nz)
  · exact ((safe.part (i:=96) (k:=8) (by decide)).whole).trans h.mlen
  · intro nz; exact ((safe.part (i:=104) (k:=8) (by decide)).whole).trans (h.metaOffset nz)
  · exact ((safe.part (i:=112) (k:=8) (by decide)).whole).trans h.xlen
  · exact ((safe.part (i:=128) (k:=8) (by decide)).whole).trans h.size
  · exact ((safe.part (i:=136) (k:=8) (by decide)).whole).trans h.flagsAt

  · exact h.name.congr (safe.part (i:=208) (by rw [topic_length b];omega))

theorem hasOffset {s : Slice} (inside : Inside q.bytes.length s) (nz : s.size ≠ 0) :
    position q s = word (q.offset+s.start) :=
  if_neg (fun hz => nz (inside.2 hz))

theorem payloadOf {pos : Nat} (b : Bounded q.bytes.length f)
    (group : f.group.start ≠ 0) (lim : f.topic.size ≤ 256)
    (data : Contents q frame m pos f) (name : AtBytes m (frame+208) (topic q f)) :
    Payload q frame (filtered frame q f m) f := by
  have g := data.group
  rw [position,if_neg group] at g
  have msg (nz : f.message.size ≠ 0) := data.msg.trans (hasOffset b.message nz)
  have metaOffset (nz : f.metadata.size ≠ 0) := data.metadata.trans (hasOffset b.metadata nz)
  have small : (topic q f).length ≤ 256 := by rw [topic_length b];exact lim
  have body (u : Memory) (i : Nat) (v : Word) (hi : i ≤ 136)
      (h : AtBytes u (frame+208) (topic q f)) :
      AtBytes (u.write64 (frame+word i) v) (frame+208) (topic q f) :=
    h.congr (keepStore _ _ (separateOffsets (i:=i) (j:=208) _ (by omega) (by omega) (.inl (by omega))))
  by_cases missing : index q f = -1
  · have no : dropMsg q f := .inl missing
    rw [filtered,if_pos missing,if_pos no]
    have sm : selectedMsg q f = {} := if_pos no
    constructor
    · rw [readAt _ frame 96 48 _ (by decide) (by decide) (by decide)];exact data.peer
    · rw [readAt _ frame 96 72 _ (by decide) (by decide) (by decide)];exact g
    · rw [readAt _ frame 96 80 _ (by decide) (by decide) (by decide)];exact data.groupLen
    · rw [sm];intro nz;exact False.elim (nz rfl)
    · rw [sm,RandomBlock.store_load];exact rfl
    · rw [readAt _ frame 96 104 _ (by decide) (by decide) (by decide)];exact metaOffset
    · rw [readAt _ frame 96 112 _ (by decide) (by decide) (by decide)];exact data.metaLen
    · rw [readAt _ frame 96 128 _ (by decide) (by decide) (by decide)];exact data.nameLen
    · rw [readAt _ frame 96 136 _ (by decide) (by decide) (by decide),flags,if_pos missing];exact data.flags
    · exact (body _ 96 _ (by decide) name)
  by_cases no : dropMsg q f
  · rw [filtered,if_neg missing,if_pos no]
    have sm : selectedMsg q f = {} := if_pos no
    constructor
    · rw [readAt _ frame 96 48 _ (by decide) (by decide) (by decide),readAt _ frame 136 48 _ (by decide) (by decide) (by decide)];exact data.peer
    · rw [readAt _ frame 96 72 _ (by decide) (by decide) (by decide),readAt _ frame 136 72 _ (by decide) (by decide) (by decide)];exact g
    · rw [readAt _ frame 96 80 _ (by decide) (by decide) (by decide),readAt _ frame 136 80 _ (by decide) (by decide) (by decide)];exact data.groupLen
    · rw [sm];intro nz;exact False.elim (nz rfl)
    · rw [sm,RandomBlock.store_load];exact rfl
    · rw [readAt _ frame 96 104 _ (by decide) (by decide) (by decide),readAt _ frame 136 104 _ (by decide) (by decide) (by decide)];exact metaOffset
    · rw [readAt _ frame 96 112 _ (by decide) (by decide) (by decide),readAt _ frame 136 112 _ (by decide) (by decide) (by decide)];exact data.metaLen
    · rw [readAt _ frame 96 128 _ (by decide) (by decide) (by decide),readAt _ frame 136 128 _ (by decide) (by decide) (by decide)];exact data.nameLen
    · rw [readAt _ frame 96 136 _ (by decide) (by decide) (by decide),RandomBlock.store_load]
    · exact (body _ 96 _ (by decide) (body _ 136 _ (by decide) name))
  · rw [filtered,if_neg missing,if_neg no]
    have sm : selectedMsg q f = f.message := if_neg no
    constructor
    · rw [readAt _ frame 136 48 _ (by decide) (by decide) (by decide)];exact data.peer
    · rw [readAt _ frame 136 72 _ (by decide) (by decide) (by decide)];exact g
    · rw [readAt _ frame 136 80 _ (by decide) (by decide) (by decide)];exact data.groupLen
    · rw [sm,readAt _ frame 136 88 _ (by decide) (by decide) (by decide)];exact msg
    · rw [sm,readAt _ frame 136 96 _ (by decide) (by decide) (by decide)];exact data.msgLen
    · rw [readAt _ frame 136 104 _ (by decide) (by decide) (by decide)];exact metaOffset
    · rw [readAt _ frame 136 112 _ (by decide) (by decide) (by decide)];exact data.metaLen
    · rw [readAt _ frame 136 128 _ (by decide) (by decide) (by decide)];exact data.nameLen
    · rw [RandomBlock.store_load]
    · exact (body _ 136 _ (by decide) name)

theorem peerRow (g : Geometry a) (i : Nat) (hi : i < a.q.entries.length) : a.readWord (a.sub i) := by
  have bound := g.subscriptions
  rw [Nat.add_mul,Nat.one_mul] at bound
  exact Args.access (p:=a.state) (n:=a.extent) (i:=a.q.subscriptions + (a.q.peer*a.q.entries.length+i)*64)
    (by simp [Args.buffers]) (by omega)

theorem topicRowRead (g : Geometry a) (i : Nat) (hi : i < a.q.entries.length) :
    a.readWord (a.topic i+8) := by
  have bound := g.table
  intro x hx
  exact Args.data_of (n:=a.extent) (p:=a.state) (by simp [Args.buffers])
    (covers.slice (i:=a.q.table+i*456) (covers.slice (i:=8) (m:=16) hx (by decide)) (by omega))

theorem subscriptionPtr (a : Args) (i : Nat) :
    (((word a.q.peer * word a.q.entries.length + word i) <<< 6) + word a.q.subscriptions) + a.state =
      a.sub i := by
  unfold Args.sub
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.add_comm _ a.state,BitVec.add_comm _ (BitVec.ofNat 64 a.q.subscriptions)]
  congr 2
  exact BitVec.shiftLeft_eq_mul_twoPow _ _

theorem topicPtr (a : Args) (i : Nat) :
    word i * 456#64 + word a.q.table + a.state = a.topic i := by
  unfold Args.topic
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.add_comm _ a.state,BitVec.add_comm _ (BitVec.ofNat 64 a.q.table)]

theorem bodyNonempty (g : Geometry a) (b : Bounded a.q.bytes.length f) :
    word f.metadata.size ||| word (selectedMsg a.q f).size = 0 ↔
      f.metadata.size = 0 ∧ (selectedMsg a.q f).size = 0 := by
  have hm := b.message.1
  have ht := b.metadata.1
  have fit := g.fit
  have sub : (selectedMsg a.q f).size ≤ f.message.size := by
    unfold selectedMsg message;split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have orZero (x y : Word) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
    exact BitVec.or_eq_zero_iff
  rw [orZero]
  have eq (i : Nat) (hi : i < 2^64) : word i = 0 ↔ i = 0 := by
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simpa [word,Nat.mod_eq_of_lt hi] using ht
    · intro h;rw [h];rfl
  rw [eq _ (by omega),eq _ (by omega)]

end Libp2p.RpcPartial
