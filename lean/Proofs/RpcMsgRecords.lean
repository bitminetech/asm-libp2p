import Proofs.RpcMsgDelivery

namespace Libp2p.RpcMsg
open Arm64
set_option maxHeartbeats 3000000
variable {a : Args} {f : Fields} {j : Nat} {h x : Word} {m t : Memory}

def recordSlot (a : Args) (f : Fields) (j : Nat) (h off : Word) (m : Memory) :=
  let p := a.state + slot a.q j
  let m := Memory.write64 (Memory.write64 m p (pendingHeader j h)) (p+8) (word a.q.peer)
  let m := Memory.write64 (Memory.write64 m (p+16) (index a.q f)) (p+24) off
  let m := Memory.write64 (Memory.write64 m (p+32) (word f.payload.size)) (p+40) a.q.now
  let m := Memory.write64 (Memory.write64 (Memory.write64 m (p+48) 0) (p+56) 0) (p+64) 0
  let m := Memory.write64 (Memory.write64 (Memory.write64 m (p+72) 0) (p+80) 0) (p+88) 0
  m

def recordAction (a : Args) (f : Fields) (j : Nat) (h off : Word) (m : Memory) :=
  let d := a.dest
  let m := Memory.write64 m (a.actions+16) (word (a.q.count+size f))
  let m := Memory.write64 (Memory.write64 m d (word (size f))) (d+8) 16
  let m := Memory.write64 (Memory.write64 m (d+16) (pendingHandle j h)) (d+24) (handle a.q)
  let m := Memory.write64 (Memory.write64 m (d+32) off) (d+40) (word f.payload.size)
  let m := Memory.write64 (Memory.write64 m (d+48) (word f.topic.size)) (d+word (size f)-8) 0
  storeBytes Memory.write8 m (d+56) (topic a.q f)


theorem publishEq (a : Args) (f : Fields) (j : Nat) (h : Word) (m : Memory) :
    publish Memory.write64 Memory.write8 a.state a.actions a.q f j h (outputOffset a.q f) m =
      recordAction a f j h (outputOffset a.q f) (recordSlot a f j h (outputOffset a.q f)
        (storeBytes Memory.write8 m (bodyDest a f) (payload a.q f))) := rfl

theorem publishSame (same : Untouched a m t) (f : Fields) (j : Nat) (h off : Word) :
    Untouched a (publish Memory.write64 Memory.write8 a.state a.actions a.q f j h off m)
      (publish Memory.write64 Memory.write8 a.state a.actions a.q f j h off t) := by
  unfold publish
  apply Untouched.bytes
  repeat apply Untouched.store
  exact same.bytes _ _

theorem slotWrite (g : Geometry a) (hi : j < a.q.heads.length) (k : Nat) (fit : k+8 ≤ 96) :
    a.editWord (a.state+slot a.q j+word k) := by
  have span := g.slotBound hi
  exact fun _ hx => .inl ((hx.slice fit).slice span)

theorem slotFirst (g : Geometry a) (hi : j < a.q.heads.length) :
    a.editWord (a.state+slot a.q j) :=
  fun _ hx => .inl ((hx.within (show 8 ≤ 96 by decide)).slice (g.slotBound hi))

theorem actionSpan (g : Geometry a) (ok : fits a.q f) :
    a.q.first+a.q.count+size f ≤ a.q.capacity := by
  have inside : a.q.first+a.q.count ≤ a.q.capacity := g.list.within
  unfold fits at ok
  omega

theorem actionWrite (g : Geometry a) (ok : fits a.q f) (k : Nat) (fit : k+8 ≤ 56) :
    a.editWord (a.dest+word k) := by
  have span := actionSpan g ok
  have sz : 56 ≤ size f := by unfold size;omega
  exact fun _ hx => .inr ((hx.slice (m:=size f) (by omega)).slice span)

theorem actionFirst (g : Geometry a) (ok : fits a.q f) : a.editWord a.dest :=
  fun _ hx => .inr ((hx.within (show 8 ≤ size f by unfold size;omega)).slice (actionSpan g ok))

theorem actionPad (g : Geometry a) (ok : fits a.q f) :
    a.editWord (word (size f)+a.dest-8) := by
  have sz : 8 ≤ size f := by unfold size;omega
  have eq : word (size f)+a.dest-8 = a.dest+word (size f-8) := by
    have r : word (size f-8) + 8 = word (size f) := by
      change word (size f-8) + word 8 = _
      unfold word
      rw [←BitVec.ofNat_add,Nat.sub_add_cancel sz]
    rw [←r];bv_omega
  rw [eq]
  exact fun _ hx => .inr ((hx.slice (m:=size f) (by omega)).slice (actionSpan g ok))

theorem actionName (g : Geometry a) (ok : fits a.q f) (b : Bounded a.q.bytes.length f)
    (r : covers (a.dest+56) (topic a.q f).length x) : a.writes x := by
  rw [topic_length b] at r
  exact .inr ((r.slice (i:=56) (m:=size f) (by unfold size;omega)).slice (actionSpan g ok))

end Libp2p.RpcMsg
