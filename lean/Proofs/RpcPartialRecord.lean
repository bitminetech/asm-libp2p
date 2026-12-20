import Proofs.RpcPartialRoom
namespace Libp2p.RpcPartial
open Arm64
set_option maxHeartbeats 3000000

def headWords (a : Args) (f : Fields) (m : Memory) :=
  let m := m.write64 (a.dest+16) (handle a.q)
  let m := m.write64 (a.dest+24) (flags a.q (index a.q f))
  let m := m.write64 (a.dest+32) (word f.topic.size)
  let m := m.write64 (a.dest+40) (word (a.q.offset+f.group.start))
  let m := m.write64 (a.dest+48) (word f.group.size)
  m.write64 (a.dest+64) (word f.metadata.size)

def metaWord (a : Args) (f : Fields) (m : Memory) :=
  if f.metadata.size = 0 then m else m.write64 (a.dest+56) (word (a.q.offset+f.metadata.start))

def msgWord (a : Args) (f : Fields) (m : Memory) :=
  let msg := selectedMsg a.q f
  if msg.size = 0 then m else m.write64 (a.dest+72) (word (a.q.offset+msg.start))

def writeRecord (a : Args) (f : Fields) (m : Memory) :=
  let m := metaWord a f (headWords a f m)
  let m := m.write64 (a.dest+80) (word (selectedMsg a.q f).size)
  storeBytes Memory.write8 (msgWord a f m) (a.dest+88) (topic a.q f)

variable {a : Args} {m n t : Memory} {f : Fields}

theorem Untouched.copy (h : Untouched a m t) (x : Word) (bs : List UInt8) :
    Untouched a (storeBytes Memory.write8 m x bs) (storeBytes Memory.write8 t x bs) := by
  induction bs generalizing x m t with
  | nil => exact h
  | cons b bs ih =>
    rw [storeBytes,storeBytes]
    apply ih
    intro y hy
    by_cases eq : y = x
    · simp [Memory.read8,Memory.write8,eq]
    · simpa [Memory.read8,Memory.write8,eq] using h y hy

theorem Untouched.recorded
    (h : Untouched a (ShellEvent.appendRecord Memory.write64 a.actions (action a.q f) m) t) :
    Untouched a (record Memory.write64 Memory.write8 a.actions a.q f m) (writeRecord a f t) := by
  change Untouched a (writeRecord a f (ShellEvent.appendRecord Memory.write64 a.actions (action a.q f) m))
    (writeRecord a f t)
  unfold writeRecord
  apply Untouched.copy
  simp only [msgWord,metaWord]
  split <;> split <;> repeat apply Untouched.store
  all_goals exact h

theorem sizeWord (g : Geometry a) (b : Bounded a.q.bytes.length f) :
    (word f.metadata.size = 0 ↔ f.metadata.size = 0) ∧
    (word (selectedMsg a.q f).size = 0 ↔ (selectedMsg a.q f).size = 0) := by
  have fit := g.fit
  have mm := b.message.1
  have mt := b.metadata.1
  have sub : (selectedMsg a.q f).size ≤ f.message.size := by
    unfold selectedMsg message;split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have eq (n : Nat) (hn : n < 2^64) : word n = 0 ↔ n = 0 := by
    constructor
    · intro h;have e := congrArg BitVec.toNat h
      simpa [word,Nat.mod_eq_of_lt hn] using e
    · intro h;rw [h];rfl
  exact ⟨eq _ (by omega),eq _ (by omega)⟩

end Libp2p.RpcPartial
