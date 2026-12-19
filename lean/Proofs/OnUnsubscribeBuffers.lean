import Proofs.OnUnsubscribeGeometry

namespace Libp2p.OnUnsubscribe
open Arm64

def Unchanged (m t : Memory) (p : Word) (n : Nat) :=
  ∀ x, covers p n x → t.read8 x = m.read8 x

def Guarded (a : Args) (m t : Memory) (P : Word → Prop) :=
  ∀ x, a.data x → ¬P x → t.read8 x = m.read8 x

def Except (m t : Memory) (P : Word → Prop) :=
  ∀ x, ¬P x → t.read8 x = m.read8 x

variable {a : Args} {m t u : Memory} {p x v : Word} {i n k : Nat} {P : Word → Prop}

theorem Unchanged.refl (m : Memory) (p : Word) (n : Nat) : Unchanged m m p n :=
  fun _ _ => rfl

theorem Unchanged.trans (h : Unchanged m t p n) (g : Unchanged t u p n) : Unchanged m u p n :=
  fun x hx => (g x hx).trans (h x hx)

theorem Unchanged.part (h : Unchanged m t p n) (fit : i+k ≤ n) :
    Unchanged m t (p+word i) k := fun _ hx => h _ (hx.slice fit)

theorem Unchanged.whole (h : Unchanged m t p 8) : t.read64 p = m.read64 p := by
  have atByte (j : Nat) (hj : j < 8) := h _ ⟨j,hj,rfl⟩
  unfold Memory.read64
  rw [atByte 0 (by decide),atByte 1 (by decide),atByte 2 (by decide),atByte 3 (by decide),
    atByte 4 (by decide),atByte 5 (by decide),atByte 6 (by decide),atByte 7 (by decide)]

theorem Unchanged.half (h : Unchanged m t p 4) : t.read32 p = m.read32 p := by
  have atByte (j : Nat) (hj : j < 4) := h _ ⟨j,hj,rfl⟩
  unfold Memory.read32
  rw [atByte 0 (by decide),atByte 1 (by decide),atByte 2 (by decide),atByte 3 (by decide)]

theorem Except.region (h : Except m t P) (off : ∀ x, covers p n x → ¬ P x) :
    Unchanged m t p n := fun x hx => h x (off x hx)

theorem Except.store (m : Memory) (p v : Word) :
    Except m (m.write64 p v) (covers p 8) := by
  intro x hx
  have ne (j : Nat) (hj : j < 8) : x ≠ p+word j := fun eq => hx ⟨j,hj,eq⟩
  have h0 : x ≠ p := by simpa [word] using ne 0 (by decide)
  simp [Memory.read8, Memory.write64, Memory.write8,h0,ne 1 (by decide),ne 2 (by decide),
    ne 3 (by decide),ne 4 (by decide),ne 5 (by decide),ne 6 (by decide),ne 7 (by decide)]

theorem keepStore (m : Memory) (v : Word) (h : disjoint p 8 x n) :
    Unchanged m (m.write64 p v) x n := (Except.store m p v).region h.flip

def Untouched (a : Args) (m t : Memory) := ∀ x, a.data x → t.read8 x = m.read8 x

theorem Untouched.buffer (h : Untouched a m t) (mem : (p,n) ∈ a.buffers) :
    Unchanged m t p n := fun _ hx => h _ (Args.data_of mem hx)

theorem Untouched.trans (h : Untouched a m t) (f : Untouched a t u) : Untouched a m u :=
  fun y hy => (f y hy).trans (h y hy)

end Libp2p.OnUnsubscribe
