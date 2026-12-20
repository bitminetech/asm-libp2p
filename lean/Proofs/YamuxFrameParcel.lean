import Proofs.YamuxFramePreserve
import Models.YamuxFramePacket

namespace Libp2p.YamuxFrame


/-- A word map with a separate validity map. No claim is made about
    initial scratch bytes or about slots not written on this path. -/
def Tracked (a : Args) (frame : Word) (m n : Arm64.Memory) (w : Nat → Option Word) :=
  Untouched a m n ∧ ∀ j v, w j = some v →
    48 ≤ j ∧ j < 256 ∧ j % 8 = 0 ∧ n.read64 (frame+word j) = v
def emptyWords : Nat → Option Word := fun _ => none
def updateWord (w : Nat → Option Word) (j : Nat) (v : Word) :=
  fun k => if k = j then some v else w k

variable {a : Args} {f : Word} {m n o : Arm64.Memory} {w : Nat → Option Word}

theorem Tracked.start (a : Args) (f : Word) (m : Arm64.Memory) :
    Tracked a f m m emptyWords := ⟨fun _ _ => rfl,fun _ _ eq => by cases eq⟩

theorem Tracked.read (h : Tracked a f m n w) (j : Nat) (v : Word) (eq : w j = some v) :
    n.read64 (f+word j) = v := (h.2 j v eq).2.2.2

theorem Tracked.move (h : Tracked a f m n w) (eq : o = n) :
    Tracked a f m o w := eq.symm ▸ h

theorem Tracked.change (h : Tracked a f m n w) (g : Nat → Option Word)
    (same : ∀ j v, g j = some v → w j = some v) :
    Tracked a f m n g := ⟨h.1,fun j v eq => h.2 j v (same j v eq)⟩

def fixed (q : MuxEndFrame.Request) :=
  (updateWord (updateWord (updateWord (updateWord (updateWord (updateWord emptyWords 48 (word q.connection)) 64 (StreamKill.slot q.kill)) 240 (word q.connection)) 248 (q.live)) 224 (q.kill.handle)) 232 (7))
def buffers (q : MuxEndFrame.Request) :=
  (updateWord (updateWord (updateWord (fixed q) 88 (StreamFree.index q.kill.free)) 72 (q.kill.free.rpc.offset)) 80 (q.kill.free.proposals.offset))
def counts (q : MuxEndFrame.Request) :=
  (updateWord (updateWord (updateWord (updateWord (buffers q) 96 (word (StreamFree.conn q.kill.free))) 104 (word (StreamFree.conn q.kill.free) + 1520)) 176 (q.kill.free.live)) 184 (q.kill.free.cursor))
def body (q : MuxEndFrame.Request) :=
  (updateWord (updateWord (updateWord (updateWord (updateWord (counts q) 128 (q.kill.free.reset.flags)) 136 (q.kill.free.tail)) 144 (q.kill.free.bytes)) 152 (q.kill.free.generation)) 192 (q.kill.free.current))
def previous (q : MuxEndFrame.Request) :=
  (updateWord (body q) 168 (q.kill.free.prev))
def left (q : MuxEndFrame.Request) :=
  (updateWord (previous q) 104 (word (StreamFree.left q.kill.free)))
def following (q : MuxEndFrame.Request) :=
  (updateWord (updateWord (left q) 160 (q.kill.free.next)) 112 (0))
def right (q : MuxEndFrame.Request) :=
  (updateWord (following q) 112 (word (StreamFree.right q.kill.free)))
def blank (q : MuxEndFrame.Request) :=
  (updateWord (right q) 120 (0))
def located (q : MuxEndFrame.Request) :=
  (updateWord (blank q) 120 (word (StreamFree.gossip q.kill.free)))
def allWords (q : MuxEndFrame.Request) :=
  (updateWord (updateWord (updateWord (located q) 200 (q.kill.free.outbound)) 208 (q.kill.free.inbound)) 216 (q.kill.free.flags))

def packet (q : MuxEndFrame.Request) :=
  if (q.kill.free.kind = 1 ∨ q.kill.free.kind = 2) ∧ q.kill.free.peer ≠ -1 then allWords q else blank q

theorem ready {q : MuxEndFrame.Request} (h : Tracked a f m n (fixed q))
    (fin : ¬MuxEndFrame.matched q) : EndPacket q f n :=
  ⟨h.read 64 _ rfl,h.read 224 _ rfl,h.read 232 _ rfl,h.read 240 _ rfl,h.read 248 _ rfl,
    fun bad => False.elim (fin bad)⟩

theorem completePacket {q : MuxEndFrame.Request} (h : Tracked a f m n (packet q))
    (valid : MuxEndFrame.Valid q) : EndPacket q f n := by
  have shared (j : Nat) (v : Word) (same : right q j = some v)
      (inside : j = 64 ∨ j = 224 ∨ j = 232 ∨ j = 240 ∨ j = 248 ∨ (72 ≤ j ∧ j ≤ 192 ∧ j ≠ 120)) :
      n.read64 (f+word j) = v := by
    apply h.read
    unfold packet
    split <;> simp only [allWords,located,blank,updateWord,if_neg (show j ≠ 120 by omega),
      if_neg (show j ≠ 200 by omega),if_neg (show j ≠ 208 by omega),if_neg (show j ≠ 216 by omega)] <;> exact same
  refine ⟨shared 64 _ rfl (by decide),shared 224 _ rfl (by decide),shared 232 _ rfl (by decide),shared 240 _ rfl (by decide),shared 248 _ rfl (by decide),?_⟩
  intro hit
  refine ⟨valid.reason hit,shared 72 _ rfl (by decide),
    shared 80 _ rfl (by decide),
    shared 88 _ rfl (by decide),
    shared 96 _ rfl (by decide),
    shared 104 _ rfl (by decide),
    shared 112 _ rfl (by decide),
    ?_,
    shared 128 _ rfl (by decide),
    shared 136 _ rfl (by decide),
    shared 144 _ rfl (by decide),
    shared 152 _ rfl (by decide),
    shared 160 _ rfl (by decide),
    shared 168 _ rfl (by decide),
    shared 176 _ rfl (by decide),
    shared 184 _ rfl (by decide),
    shared 192 _ rfl (by decide),?_⟩

  · apply h.read 120
    unfold packet
    split
    · rfl
    next no => rw [StreamFree.gossip,if_neg no];rfl
  · intro yes
    have active : (q.kill.free.kind = 1 ∨ q.kill.free.kind = 2) ∧ q.kill.free.peer ≠ -1 := by
      by_contra bad
      exact yes (by rw [StreamFree.gossip, if_neg bad];rfl)
    rw [packet,if_pos active] at h
    exact ⟨h.read 200 _ rfl,h.read 208 _ rfl,h.read 216 _ rfl⟩

theorem gossipKind (k : Word) : k - 1 < 2 ↔ k = 1 ∨ k = 2 := by
  have h : k - 1 < 2 ↔ k - 1 = 0 ∨ k - 1 = 1 := by
    rw [BitVec.lt_def,← BitVec.toNat_inj,← BitVec.toNat_inj]
    change (k-1).toNat < 2 ↔ (k-1).toNat = 0 ∨ (k-1).toNat = 1
    omega
  rw [h, BitVec.sub_eq_iff_eq_add, BitVec.sub_eq_iff_eq_add]
  rfl

theorem headerShift (w : Word) : (w + 4294967296) <<< 32 = w <<< 32 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
  change w * _ + 0#64 = _
  rw [BitVec.add_zero]


theorem generationBits (w : Word) (hw : w.toNat < 2^32) :
    ((w + 4294967296) <<< 32) >>> 32 = w := by
  rw [headerShift]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show w.toNat * 2^32 < 2^64 by omega)]
  exact Nat.mul_div_cancel _ (by decide)

theorem leftValue (q : StreamFree.Request) (h : q.prev ≠ -1) :
    q.prev * 368#64 + word q.streams + 112 = word (StreamFree.left q) := by
  rw [StreamFree.left,if_neg h,word,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.add_comm (q.prev * _)]
  rfl

theorem rightValue (q : StreamFree.Request) (h : q.next ≠ -1) :
    q.next * 368#64 + word q.streams + 120 = word (StreamFree.right q) := by
  rw [StreamFree.right,if_neg h,word,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.add_comm (q.next * _)]
  rfl

theorem peerValue (q : StreamFree.Request) (h : (q.kind = 1 ∨ q.kind = 2) ∧ q.peer ≠ -1) :
    q.peer * 184#64 + word q.peers = word (StreamFree.gossip q) := by
  rw [StreamFree.gossip,if_pos h,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.add_comm (q.peer * _)]
  rfl

end Libp2p.YamuxFrame
