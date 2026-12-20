import Proofs.RpcSubPayload

namespace Libp2p.RpcSub
open Arm64
set_option maxHeartbeats 4000000

theorem validEvent {a : Args} {f : Fields} (g : Geometry a)
    (b : Bounded a.q.bytes.length f) (lim : f.topic.size ≤ 256) : PeerTopic.Valid (notification a.q f) := by
  have list := g.list
  refine ⟨list.header,list.aligned,list.whole,list.within,list.sizeFits,?_,g.index,b.flag⟩
  simpa [PeerTopic.Request.n,notification,topic_length b] using lim

theorem handleEq {a : Args} (f : Fields) (g : Geometry a) :
    (notification a.q f).handle = handle a.q := by
  have eq : (BitVec.ofNat 32 a.q.peer).setWidth 64 = word a.q.peer := by
    apply BitVec.eq_of_toNat_eq
    simp [word,BitVec.toNat_setWidth,Nat.mod_eq_of_lt g.index,Nat.mod_eq_of_lt
      (show a.q.peer < 2^64 from Nat.lt_trans g.index (by decide))]
  simp only [PeerTopic.Request.handle,notification,Handle.pack,handle]
  rw [← eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases low : i < 32
  · simp [low,hi]
  · have high : 32 ≤ i := by omega
    have within : i-32 < 32 := by omega
    have wide : i-32 < 64 := by omega
    simp [low,high,hi,within,wide]

section
open PeerTopic

variable {q : PeerTopic.Request} {p : Word}

theorem eventFrame {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (P : M → Prop) (v : PeerTopic.Valid q)
    (byte : ∀ m, P m → ∀ x, covers p q.extent x → ∀ b, P (put m x b))
    (slot : ∀ m, P m → ∀ x, (∀ y, covers x 8 y → covers p q.extent y) → ∀ w, P (store m x w))
    (m : M) (init : P m) : P (PeerTopic.reference put store p q m) := by
  unfold PeerTopic.reference
  split
  case isFalse => exact init
  rename_i fits
  have within := v.within
  have first := v.header
  have cap := v.sizeFits
  have extent : PeerTopic.cursor q + PeerTopic.size q ≤ q.extent := by
    unfold PeerTopic.fits PeerTopic.room at fits
    omega
  have header : 40 + q.n ≤ PeerTopic.size q := by unfold PeerTopic.size; omega
  have area (j : Nat) (fit : j+8 ≤ PeerTopic.size q) :
      ∀ y, covers (PeerTopic.dest p q + word j) 8 y → covers p q.extent y := by
    intro y hy
    exact covers.slice (i:=PeerTopic.cursor q) (hy.slice fit) extent
  have beginAt : ∀ y, covers (PeerTopic.dest p q) 8 y → covers p q.extent y :=
    fun _ h => covers.slice (i:=PeerTopic.cursor q) h (by omega)
  have tailAt : ∀ y, covers (PeerTopic.tail p q) 8 y → covers p q.extent y := by
    have eq : word (PeerTopic.size q) - 8 = word (PeerTopic.size q-8) := by
      apply BitVec.sub_eq_iff_eq_add.mpr
      rw [show (8:Word) = word 8 from rfl,word,← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    rw [PeerTopic.tail,eq]
    exact area _ (by omega)
  have base : P (PeerTopic.header store p q m) := by
    unfold PeerTopic.header
    dsimp only
    have h1 := slot _ init (p+16) (fun _ h => covers.slice (i:=16) h (by unfold PeerTopic.cursor at within;omega))
      (word (q.count+PeerTopic.size q))
    have h2 := slot _ h1 _ beginAt (word (PeerTopic.size q))
    have h3 := slot _ h2 _ (area 8 (by omega)) 19
    have h4 := slot _ h3 _ (area 16 (by omega)) q.handle
    have h5 := slot _ h4 _ (area 24 (by omega)) q.subscribed
    have h6 := slot _ h5 _ tailAt 0
    exact slot _ h6 _ (area 32 (by omega)) _
  have fill (i n : Nat) (le : i+n ≤ q.n) (t : M) (ok : P t) :
      P (PeerTopic.fill q put (PeerTopic.dest p q+40) i t n) := by
    induction n generalizing i t with
    | zero => exact ok
    | succ n ih =>
      rw [PeerTopic.fill]
      refine ih (i+1) (by omega) _ (byte _ ok _ ?_ _)
      exact covers.slice (i:=PeerTopic.cursor q) (n:=PeerTopic.size q)
        (covers.slice (i:=40) (n:=q.n) ⟨i,by omega,rfl⟩ header) extent
  exact fill 0 _ (by simp) _ base

theorem eventView {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (view : M → Memory)
    (byte : ∀ m x b, view (put m x b) = (view m).write8 x b)
    (slot : ∀ m x w, view (store m x w) = (view m).write64 x w)
    (m : M) :
    view (PeerTopic.reference put store p q m) =
      PeerTopic.reference Memory.write8 Memory.write64 p q (view m) := by
  have fill (i n : Nat) (t : M) :
      view (PeerTopic.fill q put (PeerTopic.dest p q+40) i t n) =
        PeerTopic.fill q Memory.write8 (PeerTopic.dest p q+40) i (view t) n := by
    induction n generalizing i t with
    | zero => rfl
    | succ n ih => rw [PeerTopic.fill,PeerTopic.fill,ih,byte]
  unfold PeerTopic.reference
  split
  · rw [fill]
    simp only [PeerTopic.header,slot]
  rfl

theorem eventOutside (v : PeerTopic.Valid q) (p : Word) (m : Memory) :
    Except m (PeerTopic.reference Memory.write8 Memory.write64 p q m) (covers p q.extent) := by
  refine eventFrame _ _ (fun t => Except m t (covers p q.extent)) v ?_ ?_ _ (fun _ _ => rfl)
  · intro t ok x hx b y hy
    have ne : y ≠ x := fun h => hy (h.symm ▸ hx)
    exact Eq.trans (show (t.write8 x b).read8 y = t.read8 y by simp [Memory.read8,Memory.write8,ne]) (ok y hy)
  · intro t ok x hx w y hy
    exact (Except.store _ _ _ _ (fun z => hy (hx _ z))).trans (ok y hy)

end
end Libp2p.RpcSub
