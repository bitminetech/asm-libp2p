import Proofs.FanoutMaintainDraw

namespace Libp2p.FanoutMaintain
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

theorem storePatch (m : Memory) (p v : Word) :
    Patch p m.read64 (m.write64 p v).read64 m.read32 (m.write64 p v).read32 :=
  ⟨fun _ h => (keepStore m v h).whole,fun _ h => (keepStore m v h).half⟩

def Table (a : Args) (m t : Memory) :=
  Unchanged m t a.peers (184*a.q.count) ∧
  Unchanged m t a.column (Candidates.columnBytes (initial a.q))

theorem Table.inputs (g : Geometry a) (h : Table a m t) (scan : Candidates.Request)
    (cnt : scan.count = a.q.count) (st : scan.stride = a.q.stride)
    (pre : Candidates.Inputs m.read64 m.read32 a.peers a.column scan) :
    Candidates.Inputs t.read64 t.read32 a.peers a.column scan := by
  intro j hj
  obtain ⟨s,f,r,c,w,b⟩ := pre j hj
  rw [cnt] at hj
  have row := h.1.part (i := 184*j) (k := 184) (by omega)
  have col := h.2.part (g.columnFit hj)
  have addr : Candidates.entry a.column scan j = a.column + word (a.q.stride*j) := by
    unfold Candidates.entry
    rw [st]
  rw [addr] at w b ⊢
  exact ⟨(row.part (i := 4) (by decide)).half.trans s,
    (row.part (i := 72) (by decide)).whole.trans f,(row.part (i := 80) (by decide)).whole.trans r,
    (row.part (i := 160) (by decide)).whole.trans c,
    (Unchanged.whole (fun y hy => col y (hy.within (by decide)))).trans w,
    (col.part (i := 16) (by decide)).whole.trans b⟩

theorem Unchanged.seed (h : Unchanged m t a.drbg 40) (e : Seed a m.read64 m.read8) :
    Seed a t.read64 t.read8 :=
  ⟨(h.part (i := 32) (by decide)).whole.trans e.1,fun j =>
    (h _ ⟨j.val,by omega,rfl⟩).trans (e.2 j)⟩

theorem Unchanged.list (g : Geometry a) (h : Unchanged m t a.list 262144)
    (e : Candidates.Contents m.read32 a.list (pool a.q)) :
    Candidates.Contents t.read32 a.list (pool a.q) := by
  intro j v hj
  have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose
    (Nat.le_trans (pool_bound a.q) g.count)
  exact (h.part (i := 4*j) (by omega)).half.trans (e j v hj)

end Libp2p.FanoutMaintain
